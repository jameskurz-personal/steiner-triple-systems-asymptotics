#!/usr/bin/env python3
"""Second-order coefficients in Section 3: solves (3.12) for Phi_2 over Q(q), checks all
601 (type, edge) residuals, the 17 nonzero values, c_1, c_2, f, g. Needs sympy, networkx."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx
import sympy as sp
from sympy.polys.fields import field

K, q = field("q", sp.QQ)
p = 1 - q
wedge = q / (1 + q)

def vertices(g):
    return {u for edge in g for u in edge}

def triangle(x, y, z):
    return frozenset(combinations(sorted((x, y, z)), 2))

def subsets(t):
    return [frozenset(s) for i in range(4) for s in combinations(t, i)]

def first(g):
    if len(vertices(g)) != 3:
        return K.zero
    return wedge if len(g) == 2 else -q

def old(g, t):
    return (-1)**len(g & t) * sum(first((g - t) | s) for s in subsets(t))

buckets = defaultdict(list)

@lru_cache(None)
def representative(g):
    graph = nx.Graph()
    graph.add_edges_from(g)
    key = tuple(sorted(d for _, d in graph.degree))
    for h, other in buckets[key]:
        if nx.is_isomorphic(graph, other):
            return h
    buckets[key].append((g, graph))
    return g

levels = [{frozenset()}]
for i in range(6):
    levels.append({
        representative(g | {edge}) for g in levels[-1]
        for edge in combinations(sorted(vertices(g) | {2*i, 2*i+1}), 2)
        if edge not in g
    })
assert list(map(len, levels)) == [1, 1, 2, 5, 11, 26, 68]
values = {}

def second(g):
    if len(g) < 2 or len(g) > 6:
        return K.zero
    return values[representative(g)]

def extra(g):
    return 3*second(g | {(71, 72), (72, 73)}) + second(g | triangle(71, 72, 73))

def equation(h, edge):
    x, y = edge
    g = h - {edge}
    v = vertices(g)
    t = triangle(x, y, 70)
    d = sum(old(g, triangle(x, y, u)) - old(g, t) for u in v - {x, y})
    if len(g) == 1:
        d += 6/p
    d += sum(second(g | s) for s in subsets(t) if len(s) >= 2)
    rhs = q*(extra(g) - d) - p*extra(h)
    diagonal = K.one
    for z in edge:
        child = g | {(z, 90)}
        if representative(child) == h:
            diagonal += q
        else:
            rhs -= q*second(child)
    return diagonal, rhs

checks = 0
for size in range(6, 1, -1):
    for fresh in (2, 1, 0):
        for h in levels[size]:
            if h in values:
                continue
            for edge in h:
                if len(vertices(h) - vertices(h - {edge})) == fresh:
                    diag, rhs = equation(h, edge)
                    values[h] = rhs/diag
                    break
    for h in levels[size]:
        for edge in h:
            diag, rhs = equation(h, edge)
            assert diag*second(h) == rhs
            checks += 1
assert checks == 601 and sum(bool(x) for x in values.values()) == 17
u = second(frozenset({(0, 1), (1, 2)}))
v = second(triangle(0, 1, 2))
c1 = 3*wedge - q
c2 = 3*u + v - c1**2/2
for item in (u, v, c1, c2):
    print(sp.factor(item.as_expr()))

x = sp.Symbol("q")
f = (x - sp.log(1+x))/2 - x**2/12
g = (x**4/4 + 5*x**3/6 - 9*x**2/2 + 15*x/2 + 6*sp.log(1+x)
     + sp.Rational(27, 2)*(1/(1+x)-1) - 2*((1+x)**-3-1) + 6*sp.log(1-x))/6
assert sp.cancel(6*f.diff(x) - c1.as_expr()) == 0
assert sp.cancel(6*g.diff(x) - c2.as_expr()) == 0
assert f.subs(x, 0) == g.subs(x, 0) == 0
assert sp.limit(g - sp.log(1-x), x, 1, dir="-") == sp.log(2) - sp.Rational(11, 72)
print(checks, "edge tests passed, both primitives and endpoint verified")

# Table of nonzero values printed in the paper
r = q/(1+q)
TAB = {"ab ac ad ae bc de": q**2, "ab ac bc de df ef": q**2, "ab ac ad ae de": -q*r,
       "ab ac ad bc de": -q*r, "ab ac bc de df": -q*r, "ab ac ad bd cd": 2*q**2*r,
       "ab ac ad ae": 3*r**2, "ab ac ad bc": -2*(2*q+1)*r**2, "ab ac ad de": r**2,
       "ab ac bd de": r**2, "ab ac de df": r**2, "ab ac bd cd": -2*q*(q+2)*r**2,
       "ab ac ad": 2*(2*q+3)*r**2/(1+q), "ab ac bd": (q+4)*r**2,
       "ab cd": -2*q*(3-q)/((1-q)*(1+q)),
       "ab ac": 2*q*(q**4-2*q**3-7*q**2-5*q-3)/((1-q)*(1+q)**4),
       "ab ac bc": q**3*(q**2+5*q-5)/(1+q)**2}
for name, val in TAB.items():
    g_ = frozenset(tuple("abcdef".index(ch) for ch in e) for e in name.split())
    assert second(g_) == val, name
assert len(TAB) == 17
print("table of 17 values confirmed")
