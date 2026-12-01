#!/usr/bin/env python3
"""Independent hostile audit of primary. Never imports or writes into primary.

Exact integers/Fractions: every labelled graph through order six, partition and
nonstar-partition optima, special-subgraph reduction, C4-edge bound, weighted
local/global probabilities, all ordered edge-disjoint nonstar families on six
vertices, and split/tail inequalities. mpmath: finite entropy sums, constants,
and extreme parameter paths. Numeric experiments do not prove an asymptotic.
Run: python3 hostile_audit_op304.py > hostile_audit_op304.txt
"""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations, product
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import math
import time
import mpmath as mp

START = time.time()
COUNTS = Counter()


def pc(value):
    return bin(value).count('1')


def say(*a):
    print(*a, flush=True)


def check(test, *context):
    COUNTS['assertions'] += 1
    if not test:
        raise AssertionError(context)


def structures(n):
    """Ternary assignments generate all unordered bicliques, including stars."""
    edges = list(combinations(range(n), 2))
    blocks = {}
    for labels in product(range(3), repeat=n):
        left = tuple(i for i, z in enumerate(labels) if z == 1)
        right = tuple(i for i, z in enumerate(labels) if z == 2)
        if not left or not right or left > right:
            continue
        em = sum(1 << j for j, (u, v) in enumerate(edges)
                 if {labels[u], labels[v]} == {1, 2})
        check(em not in blocks, 'duplicate biclique', n, labels)
        blocks[em] = (left, right)
    nonstars = {e: ab for e, ab in blocks.items() if min(map(len, ab)) >= 2}
    subsets = []
    for vs in range(1 << n):
        em = sum(1 << j for j, (u, v) in enumerate(edges)
                 if (vs >> u & 1) and (vs >> v & 1))
        subsets.append((pc(vs), em))
    return edges, blocks, nonstars, subsets


def optima(n, edges, blocks, nonstars):
    """Exact-cover recurrence on an edge selected from the CURRENT graph."""
    byedge = [[b for b in blocks if b >> i & 1] for i in range(len(edges))]
    byedge_ns = [[b for b in nonstars if b >> i & 1] for i in range(len(edges))]
    count = 1 << len(edges)
    tau, nsopt = [0] * count, [n + 1] * count
    nsopt[0] = 0
    for graph in range(1, count):
        pivot = graph.bit_length() - 1
        tau[graph] = 1 + min(tau[graph ^ b] for b in byedge[pivot]
                             if b & graph == b)
        nsopt[graph] = min([n + 1] + [1 + nsopt[graph ^ b]
                                    for b in byedge_ns[pivot] if b & graph == b])
    return tau, nsopt


@lru_cache(None)
def Q(t, q):
    # Unordered splits: equal sides have a factor of precisely 1/2.
    return sum((R(math.comb(t, a) * math.comb(t-a, b), 1 + (a == b))
                * q ** (a*b)
                for a in range(2, t//2 + 1)
                for b in range(a, t-a+1)), R(0))


def exhaustive():
    total = 0
    data = None
    for n in range(7):
        edges, blocks, ns, subsets = structures(n)
        tau, nsopt = optima(n, edges, blocks, ns)
        c4s = [b for b in ns if pc(b) == 4]
        by_edges = Counter()
        by_deficit = Counter()
        strict = 0
        max_gap = 0
        for graph, bp in enumerate(tau):
            alpha = max(v for v, em in subsets if not graph & em)
            # Exact maximum surplus, using ALL induced vertex subsets.
            special = max(v - nsopt[graph & em] for v, em in subsets)
            check(special == n - bp, 'star removal fails', n, graph, special, bp)
            e4mask = 0
            for cycle in c4s:
                if cycle & graph == cycle:
                    e4mask |= cycle
            gap = n-alpha-bp
            check(0 <= 4*gap <= pc(e4mask), 'C4-edge bound', n, graph)
            strict += gap > 0
            max_gap = max(max_gap, gap)
            by_edges[(pc(graph), nsopt[graph])] += 1
            by_deficit[(pc(graph), n-bp)] += 1
        # Aggregate graph weights by edge count before exact rational evaluation.
        for p in [R(1, 1000), R(1, 5), R(1, 2), R(9, 10)]:
            q = p/(1-p)
            direct_q = sum((q**pc(e) for e in ns), R(0))
            check(direct_q == Q(n, q), 'size-sum Q mismatch', n, p)
            weights = [p**e*(1-p)**(len(edges)-e) for e in range(len(edges)+1)]
            for r in range(n+1):
                exact = sum((v*weights[e] for (e, z), v in by_edges.items() if z <= r), R(0))
                bound = (1-p)**len(edges)*(1+direct_q)**r
                check(exact <= bound, 'local bound', n, p, r)
                COUNTS['local_probability_checks'] += 1
            for k in range(1, n+1):
                exact = sum((v*weights[e] for (e, deficit), v in by_deficit.items()
                             if deficit >= k), R(0))
                bound = sum((math.comb(n, t)*(1-p)**math.comb(t, 2)
                             *(1+Q(t, q))**(t-k) for t in range(k, n+1)), R(0))
                check(exact <= bound, 'global bound', n, p, k)
                COUNTS['global_probability_checks'] += 1
        total += len(tau)
        say(f'EXACT n={n}: graphs={len(tau)}, bicliques={len(blocks)}, '
            f'nonstars={len(ns)}, graphs_with_tau<n-alpha={strict}, max_gap={max_gap}: PASS')
        data = (edges, blocks, ns, tau, nsopt)
    COUNTS['graphs'] = total
    return data


def families(data):
    edges, blocks, ns, tau, nsopt = data
    # Independently count every ordered valid family on [6], grouping by union.
    # Up to floor(15/4)=3 nonstar pieces are possible; no larger valid family exists.
    states = Counter({0: 1})
    all_poly = Counter({0: 1})
    for s in range(4):
        if s:
            nxt = Counter()
            for union, ways in states.items():
                for b in ns:
                    if not union & b:
                        nxt[union | b] += ways
            states = nxt
            polynext = Counter()
            for e, ways in all_poly.items():
                for b in ns:
                    polynext[e+pc(b)] += ways
            all_poly = polynext
        valid_poly = Counter()
        for union, ways in states.items():
            valid_poly[pc(union)] += ways
        for e, ways in valid_poly.items():
            check(ways <= all_poly[e], 'missing ordered-family multiplicity', s, e)
        for graph in range(1 << 15):
            if nsopt[graph] == s:
                check(states[graph] >= math.factorial(s), 'lost s! permutations', s, graph)
        for q in [R(1, 1000), R(1, 4), R(2), R(9)]:
            valid_weight = sum((ways*q**e for e, ways in valid_poly.items()), R(0))
            check(valid_weight <= Q(6, q)**s, 'product relaxation', s, q)
        COUNTS['ordered_valid_families'] += sum(states.values())
        say(f'FAMILIES [6], s={s}: ordered_valid={sum(states.values())}, '
            f'distinct_unions={len(states)}; all edge-count coefficients <= Q^s: PASS')
    check(not any(not u & b for u in states for b in ns), 'unexpected four-piece family')

    # An explicit SAME-BASE, shared-two-vertices, edge-disjoint example.
    pos = {e: j for j, e in enumerate(edges)}
    def mask(left, right):
        return sum(1 << pos[tuple(sorted((u, v)))] for u in left for v in right)
    a = mask([0, 1], [2, 3])
    b = mask([0, 1], [4, 5])
    check(not a & b and pc(a | b) == 8, 'shared-base construction')
    check(tau[a | b] == 1, 'union should be K2,4')
    # Forbidden overlapping family: two C4s sharing an edge. Q^2 must NOT
    # be interpreted as a union-probability formula for this family.
    c = mask([0, 2], [1, 4])
    check(pc(a & c) == 1, 'shared-edge construction')
    q = R(1, 4)
    check(q**(pc(a)+pc(c)) < q**pc(a | c),
          'overlap should invalidate naive union weight')
    say('OVERLAP examples: two shared vertices/zero shared edges are valid; '
        'one shared edge has wrong naive weight and is excluded before relaxation: PASS')

    k33 = mask([0, 1, 2], [3, 4, 5])
    cycles = [c for c in ns if pc(c) == 4 and c & k33 == c]
    check(tau[k33] == 1 and len(cycles) == 9, 'K3,3 optimum')
    check(all(c & d for c, d in combinations(cycles, 2)), 'K3,3 C4 packing')
    say('SHARPNESS: C4 has gap=1=e4/4; K3,3 has gap=2 but C4 packing=1: PASS')

    # Deleting an existing star center may turn a different biclique into a
    # star. This example REQUIRES a second deletion, as the paper prescribes.
    pieces = [({0}, {4}), ({0, 1}, {2, 3})]
    vertices = set(range(5))
    deletions = 0
    while any(min(len(a), len(b)) == 1 for a, b in pieces):
        a, b = next((a, b) for a, b in pieces if min(len(a), len(b)) == 1)
        center = next(iter(a if len(a) == 1 else b))
        vertices.remove(center)
        pieces = [(a-{center}, b-{center}) for a, b in pieces]
        pieces = [(a, b) for a, b in pieces if a and b]
        deletions += 1
    check(deletions == 2 and len(vertices) == 3 and not pieces, 'transient-star peel')
    say('PEEL adversary: deleting a star center creates another star; continued peeling: PASS')


def rational_inequalities():
    for m in range(6, 701):
        for j in range(3, m//2+1):
            h = m-2*j
            ratio = R(m-j+1, j) * R(1, 4)**(h+1)
            check(ratio <= (h+2)*R(1, 4)**(h+1) <= R(1, 2), 'split ratio', m, j)
            COUNTS['split_ratios'] += 1
    for t in range(4, 66):
        for q in [R(1, 10**12), R(1, 1000), R(1, 10), R(1, 4)]:
            actual = Q(t, q)
            tail = 2*math.comb(t, 2)*sum((math.comb(t-2, j)*q**(2*j)
                                         for j in range(2, t-1)), R(0))
            deriv = R(math.prod(range(t-3, t+1)), 2)*q**4*(1+q*q)**(t-4)
            last = (t*q)**4/2*(1+q*q)**t
            check(actual <= tail <= deriv <= last, 'Q tail chain', t, q)
            COUNTS['rational_Q_chains'] += 1
    for r in range(101):
        for qsum in [R(0), R(1, 10**20), R(1, 2), R(1), R(2), R(10**5)]:
            check(sum(qsum**s for s in range(r+1)) <= (1+qsum)**r,
                  'at-most r inequality', r, qsum)
    check(sum((R(15**j, math.factorial(j)) for j in range(17)), R(0)) > 2160000,
          'exponential rational certificate')
    check(1+R(11, 4)**4/2 == R(15153, 512) < 30, 'C coefficient')
    check(R(5, 4) < R(9, 8)**2, 'square root coefficient')
    for p in [R(i, 10000) for i in range(1, 2001)]:
        check((p/(1-p))**2 <= R(25, 16)*p*p <= R(5, 16)*p,
              'b constant domination', p)
    say('RATIONAL Q chains, worst-q split ratios, at-most-r sum and all explicit constants: PASS')


def pars(n, p, k):
    a = -mp.log1p(-p)
    q = p/(1-p)
    b = mp.log1p(q*q)
    c = a/2-b
    logC = mp.log1p((k*q)**4/2)
    logB = mp.log(n/k)+logC-a*(k-mp.mpf('0.5'))+b*k
    return a, q, b, c, logC, logB


def finite_sums():
    mp.mp.dps = 85
    for n, ptext, k in [(1000, '.2', 100), (2000, '.1', 240), (3000, '.05', 500)]:
        p = mp.mpf(ptext)
        a, q, b, c, logC, logB = pars(mp.mpf(n), p, mp.mpf(k))
        check(c*k >= 4 and logB < 0, 'finite hypotheses')
        # Use exact binomial integer ratios, no lgamma cancellation.
        nk = math.comb(n, k)
        terms = mp.mpf(0)
        max_step = mp.ninf
        for r in range(n-k+1):
            t = k+r
            logratio = mp.log(mp.mpf(math.comb(n, t))/nk)
            logQbound = 4*mp.log(t*q)-mp.log(2)+b*t
            logoneQ = mp.log1p(mp.exp(logQbound))
            step = logratio-a*(k*r+mp.mpf(r*(r-1))/2)+r*logoneQ
            terms += mp.exp(step)
            intermediary = r*(logB+4*mp.log1p(mp.mpf(r)/k)-c*r)
            check(step <= intermediary+mp.mpf('1e-60'), 'summand algebra', n, r)
            check(intermediary <= r*logB+mp.mpf('1e-60'), 'large-r suppression', n, r)
            if r:
                max_step = max(max_step, step/r)
        geometric = 1/(1-mp.exp(logB))
        check(terms <= geometric, 'sum versus geometric')
        say(f'FINITE n={n} p={ptext} k={k}: ck={mp.nstr(c*k, 8)}, '
            f'B={mp.nstr(mp.exp(logB), 8)}, sum/F={mp.nstr(terms, 12)}, '
            f'1/(1-B)={mp.nstr(geometric, 12)}: PASS')


def regimes():
    say('REGIMES: k=ceil(2 log(d)/p); finite d held constant is a diagnostic, '
        'not a sequence satisfying d->infinity. OUTSIDE is not a disproof.')
    say('path | log10(n) | log(d) | ck | log(B) | log(F upper)/k | proposition | explicit')
    for exponent in [8, 16, 40, 100, 400]:
        # Enough digits to resolve ceiling at these deliberately enormous n.
        with mp.workdps(exponent+90):
            nint = 10**exponent
            n = mp.mpf(nint)
            logn = mp.log(n)
            paths = [(f'd={d}', mp.mpf(d)/n) for d in [50, 100, 1000]]
            paths += [('d=exp(40)', mp.exp(40)/n),
                      ('d=loglog(n)', mp.log(logn)/n),
                      ('p=1/log(n)', 1/logn)]
            paths += [(f'p=n^-{s}', n**(-mp.mpf(s))) for s in ['0.5', '0.9', '0.99']]
            for name, p in paths:
                if not 0 < p < 1:
                    say(f'{name} | {exponent} | INVALID p>=1')
                    continue
                L = mp.log(n*p)
                k = mp.ceil(2*L/p)
                a, q, b, c, logC, logB = pars(n, p, k)
                ck = c*k
                logFper = 1+mp.log(n/k)-p*(k-1)/2
                admissible = bool(p <= mp.mpf('.2') and 4 <= k <= n and ck >= 4 and logB < 0)
                explicit = bool(p <= mp.mpf('.2') and L >= 40)
                if explicit:
                    check(admissible and logB < -mp.log(2), 'explicit theorem fails', name, exponent)
                    check(k <= n and ck >= 15-mp.mpf('1e-60'), 'explicit k/ck')
                    check(logFper <= -(mp.log(2*L)-1-p/2)+mp.mpf('1e-60'), 'first moment')
                if p <= mp.mpf('.2') and k >= 4:
                    # Check the r-dependent base far past k, all the way to n-k.
                    for r in [mp.mpf(0), 1, k/100, k, 10*k, n-k]:
                        if 0 <= r <= n-k:
                            gap = 4*mp.log1p(r/k)-c*r
                            if ck >= 4:
                                check(gap <= mp.mpf('1e-60'), 'large-r base', name, exponent)
                say(' | '.join([name, str(exponent), mp.nstr(L, 7), mp.nstr(ck, 7),
                                 mp.nstr(logB, 8), mp.nstr(logFper, 8),
                                 'PASS' if admissible else 'OUTSIDE', 'YES' if explicit else 'NO']))
                COUNTS['parameter_points'] += 1
    with mp.workdps(85):
        bound = mp.mpf(135)/8*40**3*mp.exp(-15)
        check(bound < mp.mpf('.5'), 'L=40 constant')
        say('EXPLICIT worst constant (135/8)*40^3*exp(-15) =', mp.nstr(bound, 25))
        # The endpoint p=.2 and exact d=exp(40) are realized by p=d/n<=.2.
        n = mp.ceil(5*mp.exp(40))
        p = mp.exp(40)/n
        k = mp.ceil(80/p)
        _, _, _, c, _, logB = pars(n, p, k)
        check(c*k >= 4 and logB < -mp.log(2), 'threshold endpoint')
        say('THRESHOLD d=exp(40), p just below .2: k=', k,
            'ck=', mp.nstr(c*k, 10), 'B=', mp.nstr(mp.exp(logB), 10))
        # Frieze: a fixed additive epsilon/p divided by 2 log(d)/p is
        # epsilon/(2 log(d)); the centre's relative loss is O(loglog(d)/log(d)).
        for L in [mp.log(50), mp.log(100), 40, 100, 1000, 10000]:
            relative_centre = (L-mp.log(L)-mp.log(2)+1)/L
            say('ALPHA normalized centre at log(d)=', mp.nstr(L, 7), ':',
                mp.nstr(relative_centre, 12), '; epsilon=1 normalized error=', mp.nstr(1/(2*L), 8))
        # n=exp(exp(d)) realizes d=loglog(n). Such n cannot be materialized
        # even logarithmically at d=exp(40), but the p->0 LIMIT of the bracket
        # has this exact elementary expression. These are explicitly limiting
        # diagnostics, not floating-point evaluations of the unrepresentable n.
        for L in [40, 50, 100, 1000]:
            logBlimit = -L+mp.log1p(8*mp.mpf(L)**4)-mp.log(2*L)
            logBuniform = mp.log(mp.mpf(135)/8)+3*mp.log(L)-mp.mpf(3)*L/8
            check(logBlimit < 0 and logBuniform < -mp.log(2), 'symbolic slow degree', L)
            say('SYMBOLIC d=loglog(n), log(d)=', L,
                ': limiting ck=', L, 'limiting log(B)=', mp.nstr(logBlimit, 12),
                '; proved uniform log(B) upper=', mp.nstr(logBuniform, 12))
        # Detect misuse of an overly strong additive Frieze display in a dense
        # vanishing-p range. A first-moment upper bound already excludes this
        # claimed LOWER endpoint. primary only asserts the safe first-order form.
        for exponent in [40, 100, 400]:
            n = mp.mpf(10)**exponent
            p = 1/mp.log(n)
            L = mp.log(n*p)
            centre = 2*(L-mp.log(L)-mp.log(2)+1)/p
            lower_endpoint = mp.ceil(centre-mp.mpf('.25')/p)
            a = -mp.log1p(-p)
            logEX_upper_per_k = 1+mp.log(n/lower_endpoint)-a*(lower_endpoint-1)/2
            check(logEX_upper_per_k < 0, 'dense additive adversary')
            say('DENSE ADDITIVE ADVERSARY p=1/log(n), log10(n)=', exponent,
                ': log E[X_k] upper/k=', mp.nstr(logEX_upper_per_k, 12),
                'at k=ceil(Frieze centre-.25/p); stronger additive lower bound excluded')
        lam = mp.mpf(11)/10
        check(mp.exp(-lam) > 2*mp.log(lam)/lam, 'fixed degree counterexample')
        say('FIXED DEGREE lambda=1.1: isolated_fraction=', mp.nstr(mp.exp(-lam), 10),
            '> target_fraction=', mp.nstr(2*mp.log(lam)/lam, 10))


def hashes_unchanged():
    baseline = Path('source_audit/input_hashes.json')
    if baseline.exists():
        for name, digest in json.loads(baseline.read_text()).items():
            check(hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest,
                  'audited source modified', name)
        say('READ-ONLY check: audited primary input hashes unchanged: PASS')


def main():
    say('primary_REF independent hostile audit; slug op304_ref_cn0457_hostile_audit_2026_12_01')
    data = exhaustive()
    families(data)
    rational_inequalities()
    finite_sums()
    regimes()
    hashes_unchanged()
    say('COUNTS', json.dumps(dict(COUNTS), sort_keys=True))
    say('ALL IMPLEMENTED CHECKS PASSED; elapsed_seconds=', round(time.time()-START, 3))
    say('These checks supplement the analytic referee proof; they do not certify bibliographic completeness or replace an asymptotic proof.')


if __name__ == '__main__':
    main()
