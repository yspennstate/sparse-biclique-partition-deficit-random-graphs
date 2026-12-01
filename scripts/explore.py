#!/usr/bin/env python3
"""Exact biclique partitions and independent checks for primary.

No simulation is used to certify an asymptotic statement. Enumeration is exact
through six vertices. Rational arithmetic checks the counting lemmas. High
precision arithmetic checks the finite tail formula and hostile parameter paths.
Run: python3 explore.py --output checks.json
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
import math
from pathlib import Path
import random
import time


def pc(x):
    return bin(x).count("1")


def universe(n):
    edges = list(combinations(range(n), 2))
    pos = {e: i for i, e in enumerate(edges)}
    blocks = {}
    # Independent of the size-sum counting formula: enumerate disjoint vertex sets.
    for left in range(1, 1 << n):
        available = ((1 << n) - 1) ^ left
        right = available
        while right:
            if left < right:
                mask = 0
                for u in range(n):
                    if left >> u & 1:
                        for v in range(n):
                            if right >> v & 1:
                                mask |= 1 << pos[tuple(sorted((u, v))) ]
                blocks[mask] = (left, right)
            right = (right - 1) & available
    nonstars = {m: ab for m, ab in blocks.items()
                if min(pc(ab[0]), pc(ab[1])) >= 2}
    induced = []
    for vertices in range(1 << n):
        em = sum(1 << i for i, (u, v) in enumerate(edges)
                 if vertices >> u & 1 and vertices >> v & 1)
        induced.append((pc(vertices), em))
    return edges, blocks, nonstars, induced


def tables(n):
    edges, blocks, nonstars, induced = universe(n)
    size = 1 << len(edges)
    inf = n + 1
    tau, prime = [0] * size, [inf] * size
    prime[0] = 0
    byedge = [[b for b in blocks if b >> i & 1] for i in range(len(edges))]
    byedge_ns = [[b for b in nonstars if b >> i & 1] for i in range(len(edges))]
    for mask in range(1, size):
        pivot = (mask & -mask).bit_length() - 1
        tau[mask] = 1 + min(tau[mask ^ b] for b in byedge[pivot] if b & mask == b)
        prime[mask] = min((1 + prime[mask ^ b] for b in byedge_ns[pivot]
                           if b & mask == b), default=inf)
        prime[mask] = min(prime[mask], inf)
    return edges, blocks, nonstars, induced, tau, prime


def recursive_exact(n, mask):
    """Separate recursive exact-cover implementation, choose most constrained edge."""
    edges = list(combinations(range(n), 2))
    # Generate bicliques by three-way vertex assignments, not universe().
    candidates = set()
    for assignment in range(3 ** n):
        z, left, right = assignment, [], []
        for v in range(n):
            label, z = z % 3, z // 3
            if label == 1: left.append(v)
            if label == 2: right.append(v)
        if not left or not right: continue
        em = sum(1 << i for i, (u, v) in enumerate(edges)
                 if (u in left and v in right) or (v in left and u in right))
        if em & mask == em: candidates.add(em)
    @lru_cache(None)
    def solve(rem):
        if not rem: return 0
        choices = [[b for b in candidates if b >> i & 1 and b & rem == b]
                   for i in range(len(edges)) if rem >> i & 1]
        options = min(choices, key=len)
        return 1 + min(solve(rem ^ b) for b in options)
    return solve(mask)


def q_size(t, q):
    total = F(0)
    for a in range(2, t // 2 + 1):
        for b in range(a, t - a + 1):
            multiplicity = math.comb(t, a) * math.comb(t-a, b)
            if a == b: multiplicity //= 2
            total += multiplicity * q ** (a*b)
    return total


def exhaustive():
    out, cached = [], {}
    total = 0
    for n in range(7):
        edges, blocks, ns, induced, tau, prime = data = tables(n)
        cached[n] = data
        rows = Counter()
        isolation_moments = Counter()
        deficits = Counter()
        for mask, value in enumerate(tau):
            alpha = max(s for s, em in induced if mask & em == 0)
            special = max(s - prime[mask & em] for s, em in induced)
            assert special == n - value, (n, mask, special, value)
            assert value <= n-alpha
            cycles = [m for m, (a, b) in ns.items()
                      if pc(a) == pc(b) == 2 and m & mask == m]
            cycle_edges = 0
            for m in cycles: cycle_edges |= m
            assert 4*(n-alpha-value) <= pc(cycle_edges)
            assert value >= n-alpha-len(cycles)
            isolates = sum(not any(mask >> i & 1 for i,(u,v) in enumerate(edges)
                                   if vertex in (u,v)) for vertex in range(n))
            isolation_moments[(pc(mask), isolates)] += 1
            rows[(pc(mask), prime[mask])] += 1
            deficits[n-value] += 1
        # Direct vertex-set and independent size-sum Q computations must coincide.
        for p in [F(1,100), F(1,10), F(1,5)]:
            q = p/(1-p)
            if n >= 2:
                mean = sum((count*isolates*p**e*(1-p)**(len(edges)-e)
                            for (e,isolates),count in isolation_moments.items()), F(0))
                second = sum((count*isolates**2*p**e*(1-p)**(len(edges)-e)
                              for (e,isolates),count in isolation_moments.items()), F(0))
                u=(1-p)**(n-1)
                assert mean == n*u
                assert second-mean**2 == n*u*(1-u)+n*(n-1)*p*(1-p)**(2*n-3)
            direct = sum((q**pc(m) for m in ns), F(0))
            assert direct == q_size(n, q)
            for r in range(n+1):
                exact = sum((count*p**e*(1-p)**(len(edges)-e)
                             for (e, z), count in rows.items() if z <= r), F(0))
                bound = (1-p)**len(edges)*(1+direct)**r
                assert exact <= bound
            for k in range(1, n+1):
                exact = sum((p**pc(mask)*(1-p)**(len(edges)-pc(mask))
                             for mask, v in enumerate(tau) if n-v >= k), F(0))
                ub = sum((math.comb(n,t)*(1-p)**math.comb(t,2)
                          *(1+q_size(t,q))**(t-k) for t in range(k,n+1)), F(0))
                assert exact <= ub
        total += len(tau)
        out.append({'n': n, 'graphs': len(tau), 'bicliques': len(blocks),
                    'nonstars': len(ns), 'deficit_histogram': dict(sorted(deficits.items()))})
        print(f'exhaustive n={n}: {len(tau)} graphs passed', flush=True)
    rng = random.Random(3040457)
    cross = 0
    for n in range(2, 7):
        tau = cached[n][4]
        for mask in rng.sample(range(len(tau)), min(25, len(tau))):
            assert recursive_exact(n,mask) == tau[mask]
            cross += 1
    # Verify counterexamples exactly, including failure of edge-disjoint C4 packing bound.
    edges, blocks, ns, _, tau, _ = cached[6]
    k33 = next(m for m, (a,b) in ns.items() if pc(a)==pc(b)==3)
    c4s = [m for m, (a,b) in ns.items() if pc(a)==pc(b)==2 and m & k33 == m]
    assert tau[k33] == 1 and len(c4s)==9
    assert all(x & y for x,y in combinations(c4s,2))
    return {'total_graphs':total, 'by_n':out, 'independent_recursive_cross_checks':cross,
            'K33':{'tau':1,'alpha':3,'gap_from_star_optimum':2,'edge_disjoint_C4_packing':1}}, cached


def rational_lemmas():
    ratio_checks = 0
    for m in range(6, 501):
        for j in range(3,m//2+1):
            # Worst q=1/4. Adjacent split terms decrease by a factor at most 1/2.
            assert 2*(m-j+1) <= j*4**(m-2*j+1)
            ratio_checks += 1
    count = 0
    for t in range(4,61):
        for p in [F(1,10000), F(1,100), F(1,10), F(1,5)]:
            q = p/(1-p)
            actual = q_size(t,q)
            tail = 2*math.comb(t,2)*sum((math.comb(t-2,j)*q**(2*j)
                                             for j in range(2,t-1)), F(0))
            derivative_bound = (F(t*(t-1)*(t-2)*(t-3),2)*q**4
                                *(1+q*q)**(t-4))
            assert actual <= tail <= derivative_bound
            count += 1
    print('rational weighted-sum checks passed', flush=True)
    return {'adjacent_ratio_checks':ratio_checks, 'exact_rational_tail_checks':count}


def numerical_checks():
    import mpmath as mp
    mp.mp.dps = 80
    finite = []
    for n, ps, k in [(1000,'0.2',100),(2000,'0.1',240),(5000,'0.05',500),
                      (10000,'0.01',2500)]:
        p=mp.mpf(ps); a=-mp.log1p(-p); q=p/(1-p); b=mp.log1p(q*q)
        c=a/2-b
        C=1+(k*q)**4/2
        logB=mp.log(mp.mpf(n)/k)+mp.log(C)-a*(k-mp.mpf('0.5'))+b*k
        B=mp.exp(logB)
        assert c*k >= 4 and B < 1
        # Compute the unreduced sum independently, with lgamma rather than ratio bounds.
        logF=mp.loggamma(n+1)-mp.loggamma(k+1)-mp.loggamma(n-k+1)-a*k*(k-1)/2
        ratio_sum=mp.mpf(0)
        max_base=mp.mpf(0)
        for r in range(n-k+1):
            t=k+r
            logQt=4*mp.log(t*q)-mp.log(2)+b*t
            logOneQ=mp.log(1+mp.exp(logQt))
            log_term=(mp.loggamma(n+1)-mp.loggamma(t+1)-mp.loggamma(n-t+1)
                      -a*t*(t-1)/2+r*logOneQ-logF)
            ratio_sum += mp.exp(log_term)
            if r:
                base=B*(mp.mpf(t)/k)**4*mp.exp(-c*r)
                max_base=max(base,max_base)
        assert ratio_sum <= 1/(1-B)
        assert max_base <= B
        finite.append({'n':n,'p':ps,'k':k,'ck':float(c*k), 'B':float(B),
                       'direct_sum_divided_by_F':float(ratio_sum),
                       'geometric_bound_divided_by_F':float(1/(1-B)),
                       'log_probability_bound':float(logF-mp.log1p(-B))})
    # Explicit sufficient constants: p<=1/5 and L>=40.
    # Rational certificates for every numerical constant used in the paper.
    assert sum((F(15**j, math.factorial(j)) for j in range(17)), F(0)) > 2160000
    assert F(1)+F(11,4)**4/2 == F(15153,512) < 30
    assert F(5,4) < F(9,8)**2
    assert F(1,2)-F(5,16) == F(3,16)
    assert F(1)-F(5,16) == F(11,16)
    constant_bound=mp.mpf(135)/8*40**3*mp.exp(-mp.mpf(3)/8*40)
    assert constant_bound < mp.mpf('0.5')
    assert 1+(mp.mpf(11)/4)**4/2 < 30
    assert mp.sqrt(mp.mpf(5)/4) < mp.mpf(9)/8
    # Hostile paths use logarithms of n and d so no enormous graph is generated.
    paths=[]
    for logn in [mp.mpf(100),mp.mpf(1000),mp.mpf(10000)]:
        for name,logd in [('d_loglog_n',mp.log(mp.log(logn))),
                          ('d_log_n',mp.log(logn)),
                          ('d_n_0.1',logn/10),('d_n_0.5',logn/2),
                          ('p_1_log_n',logn-mp.log(logn))]:
            logp=logd-logn
            # Adaptive precision is needed for exp(-logn) in a=-log(1-p).
            with mp.workdps(int(logn/mp.log(10))+100):
                p=mp.exp(logp); a=-mp.log1p(-p); q=p/(1-p); b=mp.log1p(q*q)
                logk=mp.log(2*logd)-mp.log(p) # continuous k; rounding only helps F
                k=mp.exp(logk)
                logB=logn-logk+mp.log(1+(k*q)**4/2)-a*(k-mp.mpf('0.5'))+b*k
                logF_over_k=1+logn-logk-p*(k-1)/2
                paths.append({'log_n':float(logn),'path':name,'log_d':float(logd),
                              'log_B':float(logB), 'ck':float((a/2-b)*k),
                              'log_F_upper_divided_by_k':float(logF_over_k),
                              'hypotheses_hold':bool((a/2-b)*k >= 4 and logB<0)})
    # The sharp coefficient cannot be asserted without np->infinity.
    c=mp.mpf(11)/10
    isolated=mp.exp(-c); candidate=2*mp.log(c)/c
    assert isolated > candidate
    assert isolated > mp.mpf("0.33") and candidate < mp.mpf("0.18")
    return {'finite_tail_checks':finite,'explicit_B_bound_at_L40':float(constant_bound),
            'hostile_parameter_paths':paths,
            'fixed_degree_counterexample':{'c':float(c),'isolated_fraction':float(isolated),
                                            'proposed_deficit_fraction':float(candidate)}}


def main():
    parser=argparse.ArgumentParser(); parser.add_argument('--output',default='checks.json')
    args=parser.parse_args(); start=time.time()
    report={'assignment':'primary','seed':3040457,'arithmetic':'exact integers and fractions; mpmath 80+ digits',
            'scope':'Exhaustive graphs n<=6, no claim of exhaustive n=40 computation.'}
    # Save each completed section so interruption does not discard checked work.
    def save():
        report['elapsed_seconds']=round(time.time()-start,3)
        Path(args.output).write_text(json.dumps(report,indent=2)+'\n')
    report['exhaustive'],_=exhaustive(); save()
    report['rational_lemmas']=rational_lemmas(); save()
    report['numerical']=numerical_checks(); save()
    report['all_checks_passed']=True; save()
    print(f'All checks passed; report written to {args.output}',flush=True)

if __name__=='__main__':main()
