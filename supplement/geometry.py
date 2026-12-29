"""Finite interval data and circular-arc reconstruction. All angles in radians."""
import math
import numpy as np
from scipy.optimize import brentq, root

L = math.pi/3
S = math.sin(L)
k = 1/math.sqrt(3)


def a(t):
    return np.sin(L-t)/S


def b(t):
    return np.sin(t)/S


def int_b(lo, hi):
    return 2*math.sin((hi+lo)/2)*math.sin((hi-lo)/2)/S


def mass(pair, right=False):
    return sum(int_b(lo, hi) if right else int_b(L-hi, L-lo) for lo, hi in pair)


def split(s, extra=0.):
    """Symmetric split, optionally with a satellite interval of length extra."""
    mid = [((L-extra)/2,(L+extra)/2)] if extra else []
    def residual(y):
        return int_b(L-y, L)+int_b(0, y)+mass(mid)-int_b(0, s)
    y = brentq(residual, 0, (L-extra)/2, xtol=1e-16)
    return [[(0., s)], [(0., y), *mid, (L-y, L)], [(L-s, L)]]


def pentagon(s):
    return split(s)


def glue(q):
    return np.array([mass(q[j])-mass(q[j-1], True) for j in range(3)])


def insertions(data):
    """Triples (sector, centre, length) of interior defects; solve for node shifts."""
    def intervals(z):
        q = [[], [], []]
        for j, x, h in data:
            q[j].append((x-h/2, x+h/2))
        for j, t in enumerate(z):
            if t > 0:
                q[j].append((0., t))
            elif t < 0:
                q[j-1].append((L+t, L))
        return [sorted(s) for s in q]
    ans = root(lambda z: glue(intervals(z)), np.zeros(3), tol=1e-11)
    if not ans.success:
        raise ArithmeticError(ans.message)
    return intervals(ans.x)


def unit(t):
    return np.stack((np.cos(t), np.sin(t)), axis=-1)


def tangent(t):
    return np.stack((-np.sin(t), np.cos(t)), axis=-1)


class Body:
    """Integrate x'=r u' around the boundary, starting at the matched switch."""
    def __init__(self, q):
        assert len(q) == 3 and max(abs(glue(q))) < 1e-11
        for row in q:
            assert all(0 <= l < r <= L for l, r in row)
            assert all(a1[1] <= a2[0] for a1, a2 in zip(row, row[1:]))
        self.q = q
        x = start = np.array([.5, -k/2+mass(q[0])])
        self.arcs = []
        for j in range(6):
            spans = q[j % 3]
            breaks = sorted({0., L, *(s for pair in spans for s in pair)})
            for l, r in zip(breaks, breaks[1:]):
                flip = any(u < (l+r)/2 < v for u,v in spans)
                radius = int((j%2 == 0) != flip)
                lo, hi = j*L+l, j*L+r
                center = x-radius*unit(lo)
                self.arcs.append((lo, hi, radius, center))
                x = center+radius*unit(hi)
        assert np.linalg.norm(x-start) < 2e-11
        self.breaks, self.ends, self.radii, self.centers = map(np.array, zip(*self.arcs))
        self.vertices = np.array([c+unit(l) for i,(l,_,r,c) in enumerate(self.arcs)
                                  if r and not self.arcs[i-1][2]])

    def support(self, t):
        idx = np.searchsorted(self.ends, np.remainder(t, 2*np.pi)).clip(0, len(self.ends)-1)
        return self.radii[idx]+np.sum(self.centers[idx]*unit(t), axis=-1)

    def area(self):
        return .5*sum(r*(hi-lo+np.dot(c, tangent(lo)-tangent(hi)))
                      for lo,hi,r,c in self.arcs)

    def segment_area(self):
        x, y = self.vertices.T
        chord = np.sum(x*np.roll(y, -1)-y*np.roll(x, -1))
        angles = np.array([2*math.asin(np.linalg.norm(a-b)/2)
                           for a,b in zip(self.vertices, np.roll(self.vertices, -1, axis=0))])
        assert abs(sum(angles)-np.pi) < 1e-10
        return (chord+sum(angles-np.sin(angles)))/2

    def trace(self):
        return np.vstack([c+unit(np.linspace(lo,hi,150)) for lo,hi,r,c in self.arcs if r])


triangle = Body([[], [], []])
