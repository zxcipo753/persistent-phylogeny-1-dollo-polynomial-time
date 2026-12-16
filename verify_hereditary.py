#!/usr/bin/env python3
"""Finite checks and a reference recognizer for hereditary loss constraints.

Public API: recognize(n, supports, fixed, allowed) returns (loss vector or
None, query count). Masks use row 1 at bit zero. fixed lists the zero sets
of the initially active characters. allowed(i, B) is a downward-closed
membership test for inactive column i, zero based. This code favors clarity
over the array representation used for the RAM bound. Python 3.9 or later.
"""
from itertools import combinations_with_replacement
from functools import lru_cache
from random import Random
from verify_1dollo_polytime import make_tree, valid_tree, valid_loss


def crossing(a, b):
    return bool(a & b and a & ~b and b & ~a)


class Failed(Exception):
    """Contradiction in a proposed closure."""


class Interrupted(Exception):
    """Budget exhausted before a requested operation."""


def propagate(cols, old, saved, seeds, ask, h, m, limit=None):
    """Run one disposable trial. None as a limit means compulsory closure."""
    left = limit

    def charge(cost):
        nonlocal left
        if left is not None:
            if left < cost:
                raise Interrupted
            left -= cost

    charge(m)
    family, losses, todo = old.copy(), saved.copy(), []

    def insert(d):
        if not d or d in family:
            return
        charge(m)
        if any(crossing(d, c) for c in family):
            raise Failed
        family.add(d)
        todo.append(d)

    for seed in seeds:
        insert(seed)
    while todo:
        d = todo.pop()
        for i, s in enumerate(cols):
            if losses[i] is None and crossing(d, s):
                charge(h)
                b = d & ~s
                if not ask(i, b):
                    raise Failed
                insert(d | s)
                insert(b)
                losses[i] = b
    return family, losses


def offers(v, local, children):
    # v is a mask of original rows. Each support here is a union of children.
    r = local[0][0]
    pending = [s for s, _ in local]
    last = None
    while r != v:
        k = next((s for s in pending if r & s and s & ~r), None)
        if k is None:
            return (r,)  # A proper connected component, including the d-1 case.
        c = r | k
        if last is None and (c == v or v ^ c in children):
            last = (v ^ r, v ^ k) + ((c,) if c != v else ())
        r = c
    if last is None:
        raise AssertionError("missing last enlargement")
    return last


def trial(cols, family, losses, choices, ask, h, m):
    budget = m
    while choices:
        retry = []
        for seed in choices:
            try:
                return propagate(cols, family, losses, [seed], ask, h, m, budget)
            except Interrupted:
                retry.append(seed)
            except Failed:
                continue
        choices, budget = retry, 2 * budget
    raise Failed


def recognize(n, supports, fixed, allowed):
    cols, red = tuple(supports), tuple(fixed)
    if n < 0 or any(d < 0 or d >= 1 << n for d in cols + red):
        raise ValueError('mask outside universe')
    m = len(cols) + len(red)
    h = min(n, m)
    calls = 0

    def ask(i, b):
        nonlocal calls
        calls += 1
        return allowed(i, b)

    if not h:
        return (0,) * len(cols), 0
    atoms = {}
    for x in range(n):
        bit = 1 << x
        profile = tuple(bool(bit & s) for s in cols + red)
        atoms[profile] = atoms.get(profile, 0) | bit
    if len(atoms) > 2 * m + 1:
        return None, 0
    family = set(atoms.values()) | {(1 << n) - 1}
    losses = [None if s else 0 for s in cols]
    try:
        family, losses = propagate(cols, family, losses, red, ask, h, m)
        while None in losses:
            s0 = cols[losses.index(None)]
            v = min((d for d in family if s0 & d == s0), key=lambda d: bin(d).count("1"))
            below = [c for c in family if c != v and c & v == c]
            children = [c for c in below if not any(c != d and c & d == c for d in below)]
            local = []
            for i, s in enumerate(cols):
                if losses[i] is not None or s & ~v:
                    continue
                if s == v:
                    losses[i] = 0
                    continue
                count = sum(bool(c & s) for c in children)
                if count < 2:
                    continue
                if v ^ s in children:
                    if ask(i, v ^ s):
                        losses[i] = v ^ s
                    else:
                        losses[i] = 0
                        family, losses = propagate(cols, family, losses, [s], ask, h, m)
                        break
                else:
                    local.append((s, count))
            else:
                if local:
                    choices = offers(v, local, children)
                    family, losses = trial(cols, family, losses, choices, ask, h, m)
        return tuple(losses), calls
    except Failed:
        return None, calls


# Independent topology index: add the next labeled leaf as the sibling of
# each existing clade (the root included). No forcing or component tests.
@lru_cache(None)
def topologies(n):
    if n == 1:
        return (frozenset([1]),)
    bit = 1 << (n - 1)
    out = []
    for tree in topologies(n - 1):
        for c in tree:
            updated = {d | bit if d != c and c & d == c else d for d in tree}
            out.append(frozenset(updated | {bit, c | bit}))
    return tuple(out)


@lru_cache(None)
def index(n):
    mapping = {}
    for j, tree in enumerate(topologies(n)):
        for a in tree | {0}:
            for b in tree | {0}:
                if b & ~a == 0:
                    key = (a ^ b, b)
                    mapping[key] = mapping.get(key, 0) | (1 << j)
    return mapping


def submasks(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0


def legal(b, maxima):
    return any(b & ~d == 0 for d in maxima)


@lru_cache(None)
def supported(n, s, maxima):
    mask = 0
    for b in submasks(((1 << n) - 1) ^ s):
        if legal(b, maxima):
            mask |= index(n).get((s, b), 0)
    return mask


def read_losses(n, tree, m):
    """Reconstruct all negative-edge descendant sets from placements alone."""
    edges, at = tree
    below = [0] * (1 + len(edges))
    for row in range(n):
        below[at[row]] |= 1 << row
    result = [0] * m
    for child in range(len(edges), 0, -1):
        parent, event = edges[child - 1]
        if event < 0:
            result[-event - 1] = below[child]
        below[parent] |= below[child]
    return tuple(result)


def check(n, data, fixed):
    cols = tuple(s for s, _ in data)
    ok = lambda i, b: legal(b, data[i][1])
    trees = index(n)[0, 0]
    for s, maxima in data:
        trees &= supported(n, s, maxima)
    masks = trees
    for d in fixed:
        masks &= index(n)[d, 0]
    losses, count = recognize(n, cols, fixed, ok)
    if bool(masks) != (losses is not None):
        raise AssertionError(('decision', n, data, fixed, losses))
    try:
        propagate(cols, set(), [None] * len(cols), fixed, ok, 1, 1)
        closed = True
    except Failed:
        closed = False
    if bool(masks) != (bool(trees) and closed):
        raise AssertionError(('extension', n, data, fixed))
    if losses is not None:
        if not valid_loss(n, cols, losses, fixed) or not all(ok(i, b) for i, b in enumerate(losses)):
            raise AssertionError(('losses', data, fixed, losses))
        tree = make_tree(n, cols, losses, fixed)
        if not valid_tree(n, cols, tree, fixed):
            raise AssertionError(('events', data, fixed, losses))
        if read_losses(n, tree, len(cols) + len(fixed)) != losses + fixed:
            raise AssertionError(('descendant sets', data, fixed, losses))
    return int(bool(masks)), count


def run():
    if offers(15, [(3, 2), (6, 2)], [1, 2, 4, 8]) != (7,):
        raise AssertionError('disconnected complement')
    # The same row states can come from different loss vectors.
    example = (3, 5)
    first = make_tree(3, example, (4, 0))
    second = make_tree(3, example, (0, 2))
    if not (valid_tree(3, example, first) and valid_tree(3, example, second)
            and read_losses(3, first, 2) == (4, 0) and read_losses(3, second, 2) == (0, 2)):
        raise AssertionError('loss replay')
    nontrivial = [s for s in range(1, 15) if s & (s-1)]
    items = []
    for s in nontrivial:
        zeros = [1 << i for i in range(4) if not s & (1 << i)]
        items.extend((s, (d,)) for d in submasks(15 ^ s))
        if len(zeros) == 2:
            items.append((s, tuple(zeros)))
    total = yes = peak = 0
    for data in combinations_with_replacement(items, 3):
        for fixed in [()] + [(x,) for x in nontrivial]:
            feasible, count = check(4, data, fixed)
            total += 1
            yes += feasible
            peak = max(peak, count)
    if (len(items), total) != (38, 108680):
        raise AssertionError('case count')
    print('four rows:', total, 'YES', yes, 'NO', total-yes, 'max queries', peak)
    rng = Random(41563)
    yes = total = 0
    for n in (5, 6, 7):
        u = (1 << n) - 1
        for j in range(500):
            data = []
            for _ in range(rng.randrange(1, 9)):
                s = rng.randrange(0, u+1)
                maxima = tuple(rng.randrange(0, u+1) & ~s for _ in range(rng.randrange(1, 5)))
                data.append((s, maxima))
            fixed = tuple(rng.randrange(0, u+1) for _ in range(j % 4))
            yes += check(n, data, fixed)[0]
            total += 1
    print('sample:', total, 'YES', yes, 'NO', total-yes)
    for k in (1, 2, 7, 31):
        data = [(6, (0,))] + [(3, (4,))] * k
        answer, probes = check(3, data, ())
        if not answer or probes < k:
            raise AssertionError(('lower bound', k))
        for i in range(1, k+1):
            bad = data.copy()
            bad[i] = (3, (0,))
            if check(3, bad, ())[0]:
                raise AssertionError(('single denied copy', k, i))
    print('PASS')


if __name__ == '__main__':
    run()

