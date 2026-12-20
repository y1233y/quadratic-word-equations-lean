"""Independent checks of the finite witnesses in Appendix A.3–A.5.

Run with Python 3 and assertions enabled. This script reads the certificates
in the Lean sources. It never writes them and is not used to prove a theorem.
For A.3 and A.4 it repeats the manuscript searches. For A.5 it replays the
table and optionally compares its literal contents with the manuscript.
"""
import re
import sys
from ast import literal_eval
from collections import defaultdict, deque
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the verification steps.")

root = Path(__file__).resolve().parents[1]


def orders(n):
    """Use the same insertion order as Entry.orders for pairing rows with witnesses."""
    if n == 0:
        yield ()
        return
    for row in orders(n - 1):
        for k in range(n):
            yield (row[:k] + (n,) + row[k:])


def has_condition_a(p):
    y = -p[0]
    for a, b in product(range(1, y), repeat=2):
        if b < a:
            continue
        vals = [(1 if x > 0 else -1) * ((abs(x) <= a) - (abs(x) > b)) for x in p]
        if vals == sorted(vals, reverse=True):
            return True
    return False


def extra(p):
    """The other three clauses of Finite check 29."""
    n = len(p)
    if n not in (4, 5):
        return False
    order = list(map(abs, p))
    y = order[0]
    idx = order.index
    edge = lambda x, z: (x < z) != (idx(x) < idx(z))
    groups = [[], [], []]
    for x in order:
        if x not in (1, y):
            groups[edge(1, x) + edge(y, x)].append(x)
    o, arms, d = groups
    for w in arms:
        if n == 4:
            if any((-z in p and edge(w, z) for z in o)):
                return True
            if any((z in p and (-w in p) == (w < z if w < y else idx(w) < idx(z)) for z in d)):
                return True
        else:
            if any((edge(z, t) and edge(w, z) != edge(w, t) for z, t in combinations(o, 2))):
                return True
            if any((-z in p and -t in p and (not edge(z, t)) for z, t in combinations(d, 2))):
                return True
    return False


def move(p, b):
    """Make one move (False means the top row wins), then normalize the top row."""
    row = tuple(range(1, len(p) + 1))
    winner, loss = (p, row) if b else (row, p)
    w = winner[0]
    k = loss.index(w) if w in loss else loss.index(-w)
    if loss[k] == w:
        after = loss[1:k] + loss[:1] + loss[k:]
    else:
        after = loss[1:k + 1] + (-loss[0],) + loss[k + 1:]
    if not b:
        return after
    pos = {abs(x): i if x > 0 else -i for i, x in enumerate(after, 1)}
    return tuple((pos[x] if x > 0 else -pos[-x] for x in p))


def target(p):
    return p[0] > 1 and 1 in p and any((1 < -x < -y < p[0] for x, y in combinations(p[1:p.index(1)], 2)))


def certificates(n):
    if n == 6:
        tables = []
        for f in (root / 'Qwe').glob('EntryPart*.lean'):
            tables.extend(((int(i), a) for i, a in re.findall('def cert(\\d+) : List Nat := \\[([^]]*)\\]', f.read_text())))
        return [int(x) for k, a in sorted(tables) for x in a.split(',')]
    data = (root / 'Qwe/EntrySmall.lean').read_text().split('def small' + str(n) + ' : List Nat := [')[1].split(']')[0]
    return list(map(int, data.split(',')))


def check_distances():
    print('n\tvertices\ttargets\tcondition_fails\tunion\treached\tmax_distance\twitnesses\tshortest\tnot_shortest\tinvalid')
    for n in range(2, 7):
        req = []
        fail = 0
        g = set()
        targets = []
        reverse = defaultdict(list)
        for row in orders(n):
            if any((max(row[:k]) == k for k in range(1, n))):
                continue
            for signs in product((-1, 1), repeat=n):
                if min(signs) == 1:
                    continue
                p = tuple((x * s for x, s in zip(row, signs)))
                g.add(p)
                if target(p):
                    targets.append(p)
                if p[0] < 0 and -1 in p:
                    h = not has_condition_a(p)
                    fail += h
                    if h or extra(p):
                        req.append(p)
        for p in g:
            for b in [False, True]:
                q = move(p, b)
                if q in g:
                    reverse[q].append(p)
        dist = dict.fromkeys(targets, 0)
        que = deque(targets)
        while que:
            p = que.popleft()
            for q in reverse[p]:
                if q not in dist:
                    dist[q] = dist[p] + 1
                    que.append(q)
        if n >= 4:
            witness = [(-3, -1, -4, 2), (-3, -1, 5, 2, -4), (-3, -2, -5, -1, -6, 4)][n - 4]
            assert witness in req and dist[witness] == [6, 10, 14][n - 4]
        cert = certificates(n) if n >= 4 else []
        assert len(req) == len(cert)
        valid = shortest = 0
        # The low six bits record the two omitted indices. The path ends at a sentinel bit.
        for start, val in zip(req, cert):
            p = start
            w = val >> 6
            length = 0
            while w > 1:
                p = move(p, w % 2)
                w >>= 1
                length += 1
                if p not in g:
                    break
            keep = [x for x in range(1, n + 1) if x not in (val % 8, (val >> 3) % 8)]
            if w != 1 or p not in g or 1 not in keep or (abs(p[0]) not in keep):
                continue
            proj = [x for x in p if abs(x) in keep]
            if len(keep) != 4 or proj != [keep[3], -keep[1], -keep[2], keep[0]]:
                continue
            valid += 1
            shortest += length == dist[start]
        print(n, len(g), len(targets), fail, len(req), sum((p in dist for p in req)), max((dist[p] for p in req), default='-'), len(cert), shortest, valid - shortest, len(cert) - valid, sep='\t')
        assert valid == shortest == len(req)
        assert fail == [0, 0, 8, 196, 3848][n - 2]
        assert len(req) == [0, 0, 12, 212, 3848][n - 2]
        if req:
            assert max((dist[p] for p in req)) == [6, 10, 14][n - 4]


def project(p, keep):
    if 1 not in keep or abs(p[0]) not in keep:
        return ()
    labels = {k: i for i, k in enumerate(keep, 1)}
    return tuple(labels[abs(x)] * (1 if x > 0 else -1)
                 for x in p if abs(x) in labels)


def five(p):
    if len(p) != 5 or not target(p):
        return False
    if any(max(map(abs, p[:k])) == k for k in range(1, 5)):
        return False
    # Contract all top gaps. Check connectivity by the bottom edges.
    h = p[0] - 1
    points = []
    for x in p:
        a, b = (h if abs(x) == 1 else abs(x) - 1), abs(x)
        points.append((a, b) if x > 0 else (b, a))
    seen = {5}
    edges = list(zip([b for a, b in points], [a for a, b in points[1:]] + [5]))
    for _ in range(4):
        for a, b in edges:
            if a in seen or b in seen:
                seen.update((a, b))
    return len(seen) == 5


def swap(p):
    return tuple((i + 1) * (1 if x > 0 else -1)
                 for i, x in sorted(enumerate(p), key=lambda t: abs(t[1])))


def predecessor(p, side):
    q = swap(p) if side else p
    k = tuple(map(abs, q)).index(1)
    if q[k] > 0:
        if not k:
            return ()
        r = q[k-1:k] + q[:k-1] + q[k:]
    else:
        if k + 1 == len(q):
            return ()
        r = (-q[k+1],) + q[:k+1] + q[k+2:]
    if side:
        r = swap(r)
    if abs(r[0]) == 1:
        return ()
    assert move(r, side) == p
    return r


def search(start, backwards):
    paths = {start: ()}
    todo = deque([start])
    while todo:
        p = todo.popleft()
        path = paths[p]
        if len(path) == 12:
            continue
        for side in (False, True):
            q = predecessor(p, side) if backwards else move(p, side)
            if not q or abs(q[0]) == 1 or q in paths:
                continue
            paths[q] = ((side,) + path if backwards else path + (side,))
            todo.append(q)
    return paths


def first_success(p):
    forward = search(p, False)
    backward = search(p, True)
    for budget in range(13):
        for q, back in backward.items():
            if len(back) > budget:
                break
            if q in forward and len(forward[q]) <= budget and target(q):
                return 'roundTrip', q, back, forward[q]
            if any(five(project(q, k)) for k in combinations(range(1, len(q)+1), 5)):
                return 'oneWay', q, back, None
    raise AssertionError(p)


def fields(row):
    raw = row.replace('true', 'True').replace('false', 'False')
    return [tuple(literal_eval(x)) for x in re.findall(r'\[[^]]*\]', raw)]


def check_return():
    source = (root/'Qwe/Local.lean').read_text().split('def witnesses : List Cert :=')[1]
    rows = [line for line in source.split('def inputs :=')[0].splitlines()
            if '.roundTrip' in line or '.oneWay' in line]
    sizes = {'roundTrip': [], 'oneWay': []}
    checked = set()
    for line in rows:
        p, q, keep, back, extra = fields(line)
        assert p not in checked
        checked.add(p)
        tag, w, path, out = first_success(p)
        assert w == q and path == back and '.' + tag in line, p
        r = project(q, keep)
        if tag == 'roundTrip':
            assert out == extra and r == (4, -2, -3, 1)
        else:
            assert five(r) and project(r, extra) == (4, -2, -3, 1)
        sizes[tag].append(max(len(back), len(out or ())))
    assert len(checked) == 71
    for tag, expected in [('roundTrip', (30, 12)), ('oneWay', (41, 8))]:
        stats = len(sizes[tag]), max(sizes[tag])
        assert stats == expected
        print('A.4', tag, 'cases', stats[0], 'maximum', stats[1], sep='\t')


def letters(row):
    return ''.join(chr((64 if x > 0 else 96) + abs(x)) for x in row)


def check_triples(manuscript):
    source = (root/'Qwe/PaperTripleCheck.lean').read_text().split('def examples :')[1]
    rows = re.findall(r'⟨(.*?)⟩', source.split('def test')[0], re.S)
    records = []
    for row in rows:
        v, w, wins, keep, z = fields(row)
        i = int(row.split(',')[-1])
        q = w
        for side in wins:
            assert abs(q[0]) != 1
            q = move(q, side)
        assert q == v and len(wins) <= 7
        assert project(w, keep) == z and five(z)
        assert project(z, [x for x in range(1, 6) if x != i]) == (4, -2, -3, 1)
        bits = ''.join(str(int(b)) for b in wins)
        records.append((letters(v), letters(w), bits, ''.join(map(str, keep)), letters(z), str(i)))
    assert len(records) == 6 and max(len(r[2]) for r in records) == 7
    if manuscript:
        table = Path(manuscript).read_text().split(r'\label{app:one-crossing}')[1]
        table = table.split(r'\end{array}')[0]
        pattern = r'\\word\{(\w+)\}&\\word\{(\w+)\}&\\word\{(\d+)\}&(\d+)&\\word\{(\w+)\}&(\d+)'
        assert re.findall(pattern, table) == records
    print('A.5', 'cases', len(records), 'maximum', 7, sep='\t')


if __name__ == '__main__':
    check_distances()
    check_return()
    check_triples(sys.argv[1] if len(sys.argv) > 1 else None)
