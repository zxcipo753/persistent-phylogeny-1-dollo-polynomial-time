"""Finite checks for the prefix selection step of Appendix D (Python 3.9+).

The run list may repeat labels. The comparison uses explicit unions,
independent of the event sweep. No full linear-time solver is implemented.
"""
from itertools import product
from random import Random


def first_prefix(d, labels):
    """First zero-based index covering at least d-1 positions, or None.

    Each label is a list of disjoint, half-open intervals in [0,d).
    Events are triples (list index, signed endpoint, weight to the right).
    """
    buckets = [[] for _ in range(d + 1)]
    buckets[0].append((-1, 0))
    for i, runs in enumerate(labels):
        for a, b in runs:
            buckets[a].append((i, 1))
            buckets[b].append((i, -1))
    buckets[d].append((-1, 0))
    events = []
    last = 0
    for x, bucket in enumerate(buckets):
        for i, sign in bucket:
            if events:
                events[-1][2] = x - last
            events.append([i, sign, 0])
            last = x

    def uncovered(end):
        depth = total = 0
        for i, sign, weight in events:
            if i < end:
                depth += sign
            if not depth:
                total += weight
        return total

    lo, hi = 0, len(labels)
    if not hi or uncovered(hi) > 1:
        return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        accept = uncovered(mid) > 1
        if accept:
            lo = mid
        else:
            hi = mid
        new = []
        depth = 0
        for i, sign, weight in events:
            if accept and i < mid:
                depth += sign
            if i < 0 or lo <= i < hi:
                new.append([i, sign, 0])
            if not depth:
                new[-1][2] += weight
        events = new
    return lo


def compare(d, labels):
    seen = set()
    expected = None
    for i, runs in enumerate(labels):
        for a, b in runs:
            seen.update(range(a, b))
        if len(seen) >= d - 1:
            expected = i
            break
    result = first_prefix(d, labels)
    if expected != result:
        raise AssertionError((d, labels, expected, result))


def runs(d, mask):
    parts = []
    for i in range(d):
        if mask & (1 << i):
            if parts and parts[-1][1] == i:
                parts[-1] = (parts[-1][0], i+1)
            else:
                parts.append((i, i+1))
    return parts


def run():
    cases = 0
    for d in range(4, 8):
        options = [runs(d, mask) for mask in range(1 << d)
                   if 2 <= bin(mask).count("1") <= d-2]
        options = [parts for parts in options if len(parts) <= 2]
        for size in (1, 2, 3):
            for labels in product(options, repeat=size):
                compare(d, labels)
                cases += 1
    print("exhaustive:", cases)
    rng = Random(31579)
    for _ in range(5000):
        d = rng.randrange(4, 250)
        labels = []
        for _ in range(rng.randrange(1, 100)):
            if labels and rng.randrange(5) == 0:
                labels.append(rng.choice(labels))
            else:
                a, b, c, e = sorted(rng.sample(range(d+1), 4))
                labels.append([(a, b), (c, e)] if rng.randrange(2) else [(a, b)])
        compare(d, labels)
    print("sample: 5000")
    print("PASS")


if __name__ == "__main__":
    run()
