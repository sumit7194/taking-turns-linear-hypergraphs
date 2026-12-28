"""Exact checks for the paper "An improved bound for the fractional chromatic number of d-degenerate linear hypergraphs".
Small linear hypergraphs, all random outcomes enumerated with fractions; Python standard library only.
These are sanity checks. The proof does not depend on them.     Usage: python3 check_L.py SEED TRIALS
Checked: (1) the identity of Lemma 2; (2) Lemma 3; (3) the relation (2) for every charge on every path, with equality;
(4) the bound (3) for E[Z], with the sum over the charges that occur; (5) the four counts of charges in Lemma 4."""
import random, sys
from fractions import Fraction as F
from itertools import combinations
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); trials = int(sys.argv[2]) if len(sys.argv) > 2 else 30

def rand_h(n, k):                                   # random linear hypergraph, triangles and 4-cycles allowed
    E = []; pool = [frozenset(c) for c in combinations(range(n), k)]; rng.shuffle(pool)
    for e in pool:
        if all(len(e & f) <= 1 for f in E): E.append(e)
    return E
def has_cycle(E, l):                                # a Berge cycle of length l = 3 or 4
    def go(path, used):
        for i, e in enumerate(E):
            if i in used or path[-1] not in e: continue
            if len(used) == l-1:
                if path[0] in e: return True
            elif any(go(path + [y], used | {i}) for y in e if y not in path): return True
        return False
    return any(go([x], frozenset()) for x in set().union(*E))

def paths(v, B, n, al, rho, md):
    """All courses of events before v: yields (probability, list of (x, q, I, weights, activated, forced), I, weights, prod(1-q))."""
    def rec(x, I, w, p, lik, hist):
        if x == v: yield p, hist, I, w, lik; return
        q = w[x]; act = {u: S for u in range(x+1, n) for S in B[u] if max(S) == x and S - {x} <= I}
        f = v in act; h = hist + [(x, q, I, w, act)]
        if q > 0 and not (md and f): yield from rec(x+1, I | {x}, tuple(F(0) if u in act else w[u] for u in range(n)), p*q, lik, h)
        yield from rec(x+1, I, tuple(min(rho, w[u]/(1-q)) if u in act else w[u] for u in range(n)), p*(1 if md and f else 1-q), lik*(1-q) if f else lik, h)
    yield from rec(0, frozenset(), (al,)*n, F(1), F(1), [])
def Z(W, K, x, I, w):                               # before the step of x; a treated vertex keeps its weight in w
    p = F(1)
    for u in W: p *= w[u] if u >= x or u in K else (1 if u in I else 0)
    return p

num = dict(hyper=0, size4=0, tri4=0, four4=0, ch4=0, tri=0, four=0, identity=0, products=0, charges=0, above=0)
for t in range(trials):
    k = 3 if rng.random() < .75 else 4; n = 7 if k == 3 else 10; E = rand_h(n, k); r = k-1; h = 2*r-1
    B = {u: [e - {u} for e in E if max(e) == u] for u in range(n)}; d = max(len(b) for b in B.values())
    edge = {frozenset(c): e for e in E for c in combinations(e, 2)}
    al, rho = rng.choice([(F(1, 6), F(1, 3)), (F(1, 10), F(1, 4)), (F(1, 5), F(1, 2))])
    num['hyper'] += 1; num['tri'] += has_cycle(E, 3); num['four'] += has_cycle(E, 4)
    if k == 4: num['size4'] += 1; num['tri4'] += has_cycle(E, 3); num['four4'] += has_cycle(E, 4)
    for v in (n-1, n-2):
        P = {md: list(paths(v, B, n, al, rho, md)) for md in (False, True)}
        assert sum(p for p, *_ in P[True]) == 1 == sum(p for p, *_ in P[False])
        left = sum(p*w[v] for p, _, _, w, _ in P[False]); right = sum(p*l*min(rho, al/l) for p, _, _, _, l in P[True])
        assert left == right; num['identity'] += 1
        cases = [(frozenset().union(*S), frozenset(max(s) for s in S)) for m in (1, 2) for S in combinations(B[v], m)][:4]
        for _ in range(4):
            W = frozenset(rng.sample(range(v), rng.randint(1, 4))); cases.append((W, frozenset(u for u in W if rng.random() < .5)))
        for W, K in cases:
            N = len(W); full = dict(pair=set(), target=set()); part = dict(pair=set(), target=set())
            for x in range(v):                      # the possible charges, from the hypergraph alone
                if x in W: continue
                second = lambda e: sorted(e)[-2]
                A = [u for u in W if u > x and frozenset((x, u)) in edge and max(edge[frozenset((x, u))]) == u and second(edge[frozenset((x, u))]) == x]
                tv = frozenset((x, v)) in edge and max(edge[frozenset((x, v))]) == v and second(edge[frozenset((x, v))]) == x
                for kind, L in (('pair', [(a, b) for a in A for b in A if a != b]), ('target', [(a, v) for a in A] if tv else [])):
                    for a, b in L:
                        R = (edge[frozenset((x, a))] - {x, a}) | (edge[frozenset((x, b))] - {x, b})
                        assert len(R) == h-1; (full if not R & W else part)[kind].add((x, a, b))
            assert len(full['pair']) <= d*N*N and len(full['target']) <= d*N and len(part['pair']) <= 2*N**3 and len(part['target']) <= 2*N*N
            for md in (False, True):
                EZ = [F(0)]*(v+1); ch = [F(0)]*(v+1)
                seen = {}
                for p, hist, I, w, _ in P[md]:
                    for (x, q, J, a, act) in hist + [(v, None, I, w, None)]:
                        key = (x, J, a); seen.setdefault(key, [F(0), q, act])[0] += p
                for (x, J, a), (p, q, act) in seen.items():
                    z = Z(W, K, x, J, a); EZ[x] += p*z
                    if x == v or x in W or p == 0: continue
                    A = [u for u in act if u in W]; M = len(A)
                    if M >= 2: L = [(s, u) for s in A for u in A if s != u]
                    elif M == 1 and md and v in act: L = [(A[0], v)]
                    else: continue
                    for s, u in L:
                        W2 = W | {x} | (act[s] - {x}) | (act[u] - {x}); z2 = Z(W2, K | {x}, x, J, a)
                        assert q*z == z2; ch[x] += p*z2; num['charges'] += 1; num['ch4'] += k == 4
                run = F(0); c = 1/(1-rho)
                for x in range(v+1):
                    assert EZ[x] <= rho**N and EZ[x] <= c**(N*N)*(al**N + c**N*run)
                    num['above'] += EZ[x] > al**N; run += ch[x]
                num['products'] += 1
print("hypergraphs %(hyper)d (with 3-cycles: %(tri)d, with 4-cycles: %(four)d); identity checked %(identity)d times; products %(products)d; charge steps %(charges)d; expectations above alpha^N: %(above)d; edge size 4: %(size4)d hypergraphs, %(tri4)d with 3-cycles, %(four4)d with 4-cycles, %(ch4)d charge steps; no failure" % num)
