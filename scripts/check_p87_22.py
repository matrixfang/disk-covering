"""Check the P87 JSON against the integer witness checked by Lean (standard library)."""
import json
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCALE = 10**9


def units(value):
    if not isinstance(value, str) or not re.fullmatch(r'-?[0-9]+(?:\.[0-9]{1,9})?', value):
        raise ValueError(f'Expected a decimal string with at most nine places: {value!r}')
    whole, _, part = value.lstrip('-').partition('.')
    return (-1 if value.startswith('-') else 1) * (int(whole)*SCALE + int(part.ljust(9, '0')))


def rotated_offsets(i):
    """Reproduce the rounded witness. Lean verifies the resulting integers exactly."""
    h = math.pi / 7
    c = math.cos(h)
    r = 1 / math.sqrt(32*c**4 - 8*c**2 + 1)
    group, k = divmod(i, 7)
    theta = 0.02074373737176855 + (2*k + (group in (1, 2))) * h
    distance = r * (4*c**2, 2*c, 4*c, 0)[group]
    return (round(SCALE * distance * math.cos(theta)),
            round(SCALE * distance * math.sin(theta)))


def check(answer, source):
    if set(answer) != {'radius', 'placements'} or len(answer['placements']) != 22:
        raise ValueError('Expected one radius and 22 placements')
    radius = units(answer['radius'])
    if radius != 253251460 or f'def radius : ℚ := {radius} / 10^9' not in source:
        raise ValueError('Radius does not match Grid.radius')
    rows = re.findall(r'^  \| (\d+|_) => \((-?\d+), (-?\d+)\)$', source, re.M)
    if len(rows) != 22:
        raise ValueError('Expected 22 Lean offsets')
    seen = set()
    for i, (item, row) in enumerate(zip(answer['placements'], rows)):
        if set(item) != {'x', 'y', 'turn'} or units(item['turn']) != 0:
            raise ValueError(f'Invalid placement {i}')
        x, y = units(item['x']) - SCALE, units(item['y']) - SCALE
        if (x, y) != rotated_offsets(i):
            raise ValueError(f'Placement {i} differs from the rounded construction')
        if x*x+y*y > SCALE*SCALE or (x, y) in seen:
            raise ValueError(f'Outside the disk or duplicate at {i}')
        if row != (str(i) if i < 21 else '_', str(x), str(y)):
            raise ValueError(f'Placement {i} differs from Grid.offsets')
        seen.add((x, y))


if __name__ == '__main__':
    check(json.loads((ROOT/'docs/n22/p87-n22-v1.json').read_text()),
          (ROOT/'DiskCovering/N22/Upper/Grid.lean').read_text())
    print('P87 n=22: radius and all 22 placements match Lean')
