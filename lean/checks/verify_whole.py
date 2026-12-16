"""Independent word-mask replay of the queue, competing clocks and output.

Use the supplied recognizer as a decision reference. Check the actual
signed event trace and parent indices, including rejected trials and
duplicate supports. The ordinary count is tested on full, unreduced inputs.
"""
from collections import Counter
from itertools import product
from random import Random
from verify_models import G, batch, crossing, recognize, run, tower, trials

if not __debug__:
    raise RuntimeError("Assertions are required")

stats = Counter()


def count(x):
    return bin(x).count("1")


def execute(n, S, A, rule, reverse=False):
    m = len(S)
    U = (1 << n) - 1
    limit = 8 * min(n, m)
    live = [i for i in range(m) if not A >> i & 1]
    fixed = [U ^ S[i] for i in range(m) if A >> i & 1]
    truth = recognize(n, [S[i] for i in live], fixed, lambda i, d: rule(live[i], d))[0] is not None
    stats["runs"] += 1
    profiles = {tuple(bool(v & 1 << r) for v in S) for r in range(n)}
    if len(profiles) > 2*m+1:
        assert not truth
        stats["early"] += 1
        return

    def credit(H, F):
        return (n+m)*(limit-len(H)) + 3*n*len(F)

    def job(H, F, D):
        cap = n+m+n*len(D)+credit(H, F)
        budget = len(D)+2*len(F)
        ticks, log = n+m, []
        H, F = set(H), list(F)
        while D:
            assert len(H) <= limit and len(D)+2*len(F) <= budget <= 3*m
            assert ticks + n*len(D)+credit(H, F) == cap
            d, D = D[0], D[1:]
            budget -= 1
            ticks += n
            if d in H:
                continue
            if any(crossing(d, t) for t in H):
                stats["conflicts"] += 1
                assert ticks <= cap
                return ticks, log, None
            H.add(d)
            C = [i for i in F if crossing(S[i], d)]
            F = [i for i in F if i not in C]
            D = [S[i] | d for i in C] + [d & ~S[i] for i in C] + D
            log.extend((i, d & ~S[i]) for i in C)
            ticks += n+m+n*len(C)
        assert ticks+credit(H, F) == cap
        assert all(not crossing(d, S[i]) for d in H for i in F)
        return ticks, log, (H, F)

    ticks, log, state = job({0, U}, live, fixed)
    if not all(rule(i, d) for i, d in log):
        state = None
    def owner(u):
        return min((v for v in H if u & v == u), key=count)

    def spent():
        return H - {owner(S[i]) for i in F}

    passes = 0
    while state and state[1]:
        H, F = state
        spent0 = spent()
        old = ticks+3*credit(H,F)
        passes += 1
        assert passes <= 2*limit+1
        W = owner(S[F[0]])
        ids = [i for i in F if owner(S[i]) == W]
        easy = [i for i in ids if S[i] in H or W ^ S[i] in H]
        for i in ids:
            if S[i] == W:
                assert i in easy
                continue
            # One gap probe and one child-size lookup, even for interleaved children.
            bit = (W ^ S[i]) & -(W ^ S[i])
            C = max((d for d in H if d != W and d & W == d and d & bit),
                    key=count, default=0)
            assert (count(C)+count(S[i]) == count(W)) == (i in easy)
        requests = [(i,W ^ S[i]) for i in easy if S[i] not in H]
        log.extend(requests)
        ticks += n+m+n*len(easy)
        D = [S[i] for i,d in requests if not rule(i,d)]
        R = [i for i in F if i not in easy]
        local = [S[i] for i in ids if i in R]
        if D:
            stats["denials"] += 1
            w, raw, state = job(H,R,D)
            log.extend(raw)
            ticks += w
            if not all(rule(i,d) for i,d in raw):
                state = None
        elif not local:
            state = H,R
        else:
            # Either discovery order is allowed. Repeated labels test prefix stability.
            if reverse:
                local.reverse()
            order = [local.pop(0)]
            union = order[0]
            while True:
                x = next((v for v in local if v & union), 0)
                if not x:
                    break
                order += [x,x]
                union |= x
                local.remove(x)

            def cut(target):
                r = 0
                for t in order:
                    if target & (r|t) == target:
                        return r,t
                    r |= t
                raise AssertionError("target not covered")
            if union != W:
                choices = [union]
                stats["components"] += 1
            else:
                r,t = cut(W)
                if W ^ r in H:
                    stats["second prefix"] += 1
                    r,t = cut(r)
                choices = [W^r,W^t] + ([r|t] if r|t != W else [])
            assert all(x not in H for x in choices)
            jobs = [job(H,R,[d]) for d in choices]
            cap = n+m+n+credit(H,R)
            wins = [(w,i) for i,(w,raw,z) in enumerate(jobs)
                    if z is not None and all(rule(i,d) for i,d in raw)]
            end,win = min(wins, default=(cap,None))
            state = jobs[win][2] if win is not None else None
            ticks += 3*end
            for w,raw,z in jobs:
                if w <= end:
                    log.extend(raw)
                else:
                    stats["cancelled"] += 1
        if state:
            oldH = H
            H,F = state
            assert oldH <= H and spent0 <= spent()
            assert len(H)+len(spent()) > len(oldH)+len(spent0)
        assert ticks+(3*credit(*state) if state else 0) <= old+8*(n+m)
    assert n*len(log) <= ticks <= 400*n*m
    assert all(i in live and not d & S[i] for i,d in log)
    assert bool(state) == truth, (n,S,A,truth,state)
    if not state:
        stats["failed"] += 1
        return
    H,F = state
    events = []
    for i,v in enumerate(S):
        if A >> i & 1:
            if U ^ v:
                events.append((U ^ v,i,0))
        else:
            gain = owner(v)
            d = gain ^ v
            assert d in H and rule(i,d)
            if gain:
                events.append((gain,i,1))
            if d:
                events.append((d,i,0))
    events.sort(key=lambda e: -count(e[0]))
    assert len(events) <= 2*m
    last = [0]*n
    values = [A]
    for j,(v,i,b) in enumerate(events,1):
        p = last[(v & -v).bit_length()-1]
        expected = max([0]+[k for k,(e,_,_) in enumerate(events[:j-1],1) if e & v == v])
        assert p == expected
        assert values[p] >> i & 1 != b
        values.append(values[p] ^ (1 << i))
        for x in range(n):
            if v & 1 << x:
                last[x] = j
    assert all((values[last[x]] >> i & 1) == (v >> x & 1)
               for x in range(n) for i,v in enumerate(S))
    stats["emitted"] += 1


def main():
    for S in product(range(8), repeat=3):
        for A in range(8):
            for b in range(3):
                execute(3,S,A,lambda i,d: count(d) <= (i+b)%3)
    rng = Random(9421)
    for _ in range(12000):
        n,m = rng.randrange(1,11),rng.randrange(1,12)
        S = [rng.randrange(1<<n) for _ in range(m)]
        A = rng.choice((0,0,rng.randrange(1<<m)))
        L = [[rng.randrange(1<<n) for _ in range(rng.randrange(1,5))] for _ in S]
        execute(n,S,A,lambda i,d: any(not d & ~s for s in L[i]), rng.randrange(2))
    print("Schedules and actual output PASS", dict(stats))
    ordinary = 5
    for k in range(7):
        b = tuple(tower(k,True)[1])
        residual = batch(G(b), (b[-2],))
        assert residual == G(b[:-2], (7,))
        assert run(residual,False) == (False,ordinary)
        cycle = tuple(tower(k,False)[1])
        assert run(G(cycle),True) == (False,3*2**k-2)
        if k:
            side = trials(trials(residual,False)[1][0],False)[0][0]
            children = trials(side,False)
            assert len(children)==3 and not trials(children[0][0],False) and not trials(children[1][0],False)
        print("Depth", k, "active", 3*2**k-2, "ordinary failed trial", ordinary, "PASS")
        ordinary = ordinary*3+5


if __name__ == "__main__":
    main()
