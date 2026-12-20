#!/usr/bin/env python3
"""Check selected chains in both declaration graphs exported by AuditRoutes."""
import csv
import sys
from collections import deque
from pathlib import Path

root = Path(__file__).resolve().parents[1]
lake = root / '.lake'
names = ('all-references', 'body-references')
graphs = []
for name in names:
    data = {}
    with (lake / (name + '.tsv')).open(encoding='utf-8') as src:
        for line in src:
            mod, decl, *outgoing = line.rstrip('\n').split('\t')
            data[decl] = outgoing
    graphs.append({k: sorted(x for x in v if x in data) for k, v in data.items()})

if graphs[0].keys() != graphs[1].keys():
    raise SystemExit('Different sets of scanned declarations')
def lookup(name, allow_absent=False):
    if name in graphs[0]:
        return name
    ids = [k for k in graphs[0] if k.endswith('.' + name)]
    if len(ids) == 1:
        return ids[0]
    # Only two obsolete, removed helpers may be absent from both graphs.
    if not ids and allow_absent and name in ('Innermost.safe_ok', 'Markers.expose'):
        return name
    raise ValueError(f'{name} has {len(ids)} matches {ids[:4]}')

def segment(graph, src, dst):
    seen = {src: None}
    queue = deque([src])
    while queue:
        x = queue.popleft()
        if x == dst:
            trail = []
            while x is not None:
                trail.append(x)
                x = seen[x]
            return trail[::-1]
        for y in graph.get(x, []):
            if y not in seen:
                queue.append(y)
                seen[y] = x
    return []

def route(graph, points):
    path = points[:1]
    for a, b in zip(points, points[1:]):
        chain = segment(graph, a, b)
        if not chain:
            return []
        path.extend(chain[1:])
    return path

ids = dict(zip('123V', ['Qwe.Paper.theorem1','Qwe.Paper.theorem2',
                       'Qwe.Paper.corollary3','Qwe.Paper.verified']))
ok = bad = absent = 0
rules = root / 'routes.txt'
with (lake / 'routes.tsv').open('w', newline='', encoding='utf-8') as f:
    writer = csv.writer(f, delimiter='\t', lineterminator='\n')
    writer.writerow(['section','root','via','target','expected','full','body','body_path'])
    for line_no, line in enumerate(rules.read_text(encoding='utf-8').splitlines(),1):
        line = line.partition('#')[0].strip()
        if not line:
            continue
        sec, group, mode, *tokens = line.split()
        assert mode in ('+', '-') and tokens
        roots = [ids[k] for k in group] if group[0] in ids else [lookup(group)]
        for start in roots:
            case = f'line {line_no}, {start}, {line}'
            try:
                points = [start] + [lookup(x) for x in tokens[:-1]] + [lookup(tokens[-1],mode=='-')]
            except ValueError as err:
                print('MISSING', case, err)
                bad += 1
                break
            expected = mode == '+'
            full, body = [route(g, points) for g in graphs]
            if mode == '-' and len(points)>2 and not all(route(g, points[:-1]) for g in graphs):
                print('UNREACHED PREFIX', case)
                bad += 1
                continue
            writer.writerow([sec,start,' '.join(points[1:-1]),points[-1],mode,
                            int(bool(full)),int(bool(body)), ' → '.join(body)])
            if bool(full) != expected or bool(body) != expected:
                print('FAIL', case, 'full',bool(full),'body',bool(body))
                bad += 1
            else:
                ok += 1
                absent += int(not expected)
print(f'Ordered proof routes: {ok} passed ({ok-absent} required, {absent} excluded), {bad} failed.')
sys.exit(int(bad != 0))
