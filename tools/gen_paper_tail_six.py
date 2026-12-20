"""Generate §11.1 six-name guides for the cases outside the inner-chord table."""
from pathlib import Path

from gen_five_six import orders, signs, shapes, arm
from gen_paper_six import check_group, guides


def same(row, i, j, e):
    above = i < abs(e) < j
    below = row.index(-i) < row.index(e) < row.index(-j)
    return (e < 0) == (above == below)


def interior(row, e):
    return abs(e) < row[0] and row.index(e) < row.index(1)


def outer(x):
    for order in orders(5):
        for tail in signs([6 if i == x else i for i in order]):
            row = (x,) + tail
            if 1 not in row or row.index(1) < 3 or not arm(row):
                continue
            if any(max(map(abs, row[:i])) <= i for i in range(1, 6)):
                continue
            extras = [e for i, j in shapes(row) for e in row
                      if abs(e) not in (1, row[0], i, j) and same(row, i, j, e)]
            if extras and not any(interior(row, e) for e in extras):
                yield row


def build():
    rows = {x: list(outer(x)) for x in (4, 5, 6)}
    all_rows = sum(rows.values(), [])
    assert len(all_rows) == 177
    paths = guides(all_rows)
    out = Path(__file__).resolve().parent.parent / 'Qwe'
    name = 'PaperTailSix'

    def emit(suffix, imports, code):
        text = ''.join(f'import Qwe.{m}\n' for m in imports)
        text += '''
/-! §11.1. Six-name inputs with a nonempty tail and all witnesses
of equal traversal direction outside the interior. The lists are
certificates for the same exchange graphs as Appendix A.2. -/
namespace Qwe.Rauzy.PaperChord.TailSix
open PaperSix
set_option maxRecDepth 16384
set_option maxHeartbeats 42000000

'''
        (out / f'{name}{suffix}.lean').write_text(
            text + code + '\nend Qwe.Rauzy.PaperChord.TailSix\n')

    groups = {}
    sizes = []
    chunk = 12
    first = 0
    data = ''
    for x, rs in rows.items():
        parts = []
        for q in range(0, len(rs), chunk):
            idx = len(sizes)
            group = rs[q:q+chunk]
            m = len(group)
            data += f'def row{idx} : List Local.Row := {list(map(list, group))}\n'
            data += f'def paths{idx} : List Guide := [\n  ' + ',\n  '.join(paths[first:first+m]) + ']\n\n'
            parts.append(idx)
            sizes.append(m)
            first += m
        groups[x] = parts
    emit('Data', ['PaperInnerCheck'], data)
    for i, size in enumerate(sizes):
        check = check_group(f'check{i}', f'row{i}', f'paths{i}', size, inner=True)
        emit(f'Part{i}', [name + 'Data'], check + '\n')
    for x, ids in groups.items():
        texts = ' ++ '.join(f'row{i}' for i in ids)
        proof = f'theorem group{x} : group {x} swap{x} = {texts} := by decide +kernel\n'
        emit(f'Head{x}', [name + 'Data', name + 'Rows'], proof)

    imports = [f'{name}Part{i}' for i in range(len(sizes))] + [f'{name}Head{x}' for x in rows]
    proof = '''theorem checked (p : Local.Row) (m : p ∈ inputs) : Lifted p ∧ Inner.Loop p := by
  rw [inputs,group4,group5,group6] at m
  simp only [List.mem_append] at m
'''
    for x, ids in reversed(list(groups.items())):
        if x != 4:
            proof += '  rcases m with m|m\n  case inr =>\n'
        indent = '    ' if x != 4 else '  '
        for i in reversed(ids[1:]):
            proof += f'{indent}rcases m with m|m\n{indent}case inr => exact Inner.verify_all check{i} p m\n'
        proof += f'{indent}exact Inner.verify_all check{ids[0]} p m\n'
    emit('Verify', imports, proof)


if __name__ == '__main__':
    build()
