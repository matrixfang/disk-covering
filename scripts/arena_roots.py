"""Rebuild both KKT roots from MinMax Arena and check the Lean witnesses."""
import argparse
import json
import re
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import numpy as np
from flint import arb, arb_mat, ctx

ROOT = Path(__file__).resolve().parents[1]
# Lean label -> zero-based Arena placement. Rotation is determined by the pinned contact.
ORDER = {
    11: [7, 10, 1, 2, 9, 3, 0, 6, 4, 8, 5],
    21: [8, 17, 14, 16, 12, 20, 10, 13, 15, 18, 9, 3, 2, 5, 7, 6, 1, 0, 4, 11, 19],
}


def equations(source):
    """Parse just the quadratic polynomials, excluding all certificate data."""
    rows = source.split('def F (z : Z) : Z\n')[1].split('def numerator')[0]
    result = []
    for line in rows.strip().splitlines():
        poly = []
        for term in line.split(' => ')[1].split(' + '):
            if not re.fullmatch(r'\(-?\d+\)( \* z \d+){0,2}', term):
                raise ValueError(term)
            c, *indices = map(int, re.findall(r'-?\d+', term))
            poly.append((c, indices))
        result.append(poly)
    return result


def evaluate(polys, x):
    n = len(x)
    f, jac = arb_mat(n, 1), arb_mat(n, n)
    for i, row in enumerate(polys):
        for c, ids in row:
            value = arb(c)
            for k, j in enumerate(ids):
                value *= x[j]
                jac[i, j] += c if len(ids) == 1 else c*x[ids[1-k]]
            f[i, 0] += value
    return f, jac


def events(centers, radius):
    """Numerical near-maxima, used only to initialize Newton."""
    found = {}
    for arity in (2, 3):
        for ids in combinations(range(len(centers)), arity):
            a, *rest = centers[list(ids)]
            if arity == 2:
                b, = rest
                v = b - a
                p = v * ((b+a) @ v) / (2 * (v @ v))
                if p @ p > 1:
                    continue
                w = np.array([-v[1], v[0]]) * np.sqrt((1-p @ p)/(v @ v))
                candidates = (p+w, p-w)
            else:
                m = np.array(rest) - a
                if abs(np.linalg.det(m)) < 1e-12:
                    continue
                q = a + np.linalg.solve(2*m, (m*m).sum(axis=1))
                if q @ q >= 1:
                    continue
                candidates = (q,)
            for q in candidates:
                d = np.linalg.norm(q-a)
                nearest = np.linalg.norm(centers-q, axis=1).min()
                if abs(d-radius) < 1e-8 and d-nearest < 1e-10:
                    if ids in found:
                        raise ValueError('Ambiguous boundary intersection')
                    found[ids] = q
    return found


def start(n, answer, polys, sites, s, rods):
    points = answer['placements']
    if len(points) != n or sorted(ORDER[n]) != list(range(n)):
        raise ValueError('Bad placement count or permutation')
    centers = np.array([[float(points[i][k])-1 for k in 'xy'] for i in ORDER[n]])
    detected = events(centers, float(answer['radius']))
    active = sorted(set().union(*detected))
    if active != [i for i in range(n) if (n, i) != (21, 14)]:
        raise ValueError('Unexpected active sites')
    centers = centers[active]
    # Recover incidences from squared distances in the Lean system.
    contacts = {}
    for row in polys[:rods]:
        xs = {a for _, ids in row for a in ids if a % 2 == 0 and a != s}
        center, = xs.intersection(sites)
        other = xs - {center}
        contacts.setdefault(next(iter(other), None), []).append(sites.index(center))

    def key(ids):
        return tuple(sorted(active[i] for i in ids))

    if set(detected) != {key(ids) for ids in contacts.values()}:
        raise ValueError('Arena contacts do not match the Lean equations')
    print(f'n={n}: {len(detected)} events, {len(active)} active sites')
    u, v = detected[key(contacts.pop(None))]
    rotation = np.array([[u, -v], [v, u]])
    x = np.zeros(len(polys))
    for i, p in zip(sites, centers):
        x[i:i+2] = p @ rotation
    for i, ids in contacts.items():
        x[i:i+2] = detected[key(ids)] @ rotation
    x[s] = float(answer['radius'])**2
    # Stationarity and normalization are linear in the multipliers.
    f, jac = evaluate(polys, list(map(arb, x)))
    mat = np.array(jac.tolist(), dtype=float)[:, s+1:]
    rhs = -np.array(f.tolist(), dtype=float).ravel()
    x[s+1:] = np.linalg.lstsq(mat, rhs, rcond=None)[0]
    return list(map(arb, x))


def rebuild(n, answer):
    folder = ROOT / 'DiskCovering' / f'N{n}'
    source = (folder / 'Exact' / ('Input.lean' if n == 11 else 'E21Input.lean')).read_text()
    polys = equations(source)
    sites, s, rods = (range(34, 56, 2), 56, 45) if n == 11 else (range(0, 40, 2), 92, 68)
    x = start(n, answer, polys, sites, s, rods)
    for _ in range(8):
        f, jac = evaluate(polys, x)
        step = jac.solve(f)
        x = [(v-step[i, 0]).mid() for i, v in enumerate(x)]
    f, _ = evaluate(polys, x)
    if not max(abs(t) for t in f.entries()) < arb('1e-110'):
        raise ValueError('Newton residual too large')
    # Only now compare against the published box, including all multipliers.
    expected = list(map(int, re.findall(r'=> (-?\d+)$', source.split('def numerator')[1], re.M)))
    actual = [round(Fraction(v.str(115, radius=False))*10**88) for v in x]
    if actual != expected:
        raise ValueError(f'n={n}: box midpoint mismatch')
    print(f'n={n}: {len(x)} numerators match, r = {x[s].sqrt().str(65)}')
    rounded = [Fraction(round(Fraction(actual[j], 10**64)), 10**24)
               for i in sites for j in (i, i+1)]
    pairs = list(zip(rounded[::2], rounded[1::2]))
    if n == 21:
        # Choose the rightmost hundredth on the axis covering all five
        # auxiliary points with room for the interval estimates in Slack21.
        slack = (folder / 'Upper/Slack21.lean').read_text()
        witnesses = re.findall(r'theorem slack\d+_14 .*?d \(\((-?\d+)/10000000\), \((-?\d+)/10000000\)\)', slack)
        if len(witnesses) != 5:
            raise ValueError('Missing auxiliary points')

        def works(k):
            return all((k*10**5-int(a))**2 + int(b)**2 < 2628000**2
                       for a, b in witnesses)

        k = max(i for i in range(-100, 101) if works(i))
        if f'| 14 => (({k}/100), 0)' not in (folder / 'Exact/Coords21.lean').read_text():
            raise ValueError('Slack center mismatch')
        print('Realized21.lean: exact witness and slack disk 14 match')
        return None
    target = folder / 'Upper/RationalBound.lean'
    old = target.read_text()
    rows = ''.join(f'  | {i if i<n-1 else "_"} => ({a}, {b})\n' for i, (a, b) in enumerate(pairs))
    new = old.split('open Rational\n')[0] + 'open Rational\n' + (
        f'-- Refined from MinMax Arena P87 n={n} (CC BY 4.0). See REFERENCES.md and scripts/arena_roots.py.\n'
        f'def centers : Fin {n} → Point\n' + rows + '\ndef bound' + old.split('\ndef bound')[1])
    return target, new


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='update rational witness tables')
    args = parser.parse_args()
    ctx.dps = 150
    data = json.loads((ROOT / 'third_party/minmax-p87.json').read_text())
    tables = [res for n in ORDER if (res := rebuild(n, data['instances'][str(n)]['answer'])) is not None]
    for target, new in tables:
        if new != target.read_text():
            if not args.write:
                raise ValueError(f'{target.name}: rational witness mismatch')
            target.write_text(new)
            print(f'{target.name}: updated')
        else:
            print(f'{target.name}: rational centers match')
