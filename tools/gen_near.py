"""Find short incoming paths. Lean verifies the sources, moves and targets."""

from collections import deque
from pathlib import Path

from gen_five_six import inputs, kernel, move, shapes


def active(row):
    if row[0] <= 1 or 1 not in row:
        return None
    head = row[0]
    lower = [abs(value) for value in row]
    for i, j in shapes(row):
        for extra in range(2, len(row) + 1):
            if extra in (head, i, j):
                continue
            if extra >= head and lower.index(extra) >= row.index(1):
                continue
            if kernel(row, [1, head, i, j, extra]) is None:
                return i, j, extra
    return None


def swap_rows(row):
    indexed = sorted((abs(value), value, k) for k, value in enumerate(row))
    return tuple((1 if value > 0 else -1) * (k + 1) for _, value, k in indexed)


def predecessor(row):
    position = [abs(value) for value in row].index(1)
    if row[position] > 0:
        if position == 0:
            return None
        return row[position - 1:position] + row[:position - 1] + row[position:]
    if position == len(row) - 1:
        return None
    return (-row[position + 1],) + row[:position + 1] + row[position + 2:]


def forward(target):
    """Search backwards from the target, storing moves in forward order."""
    queue = deque([(target, ())])
    seen = {target}
    while queue:
        row, path = queue.popleft()
        if hit := active(row):
            return row, path, hit
        if len(path) == 12:
            continue
        for side in range(2):
            source = predecessor(swap_rows(row) if side else row)
            if source is None:
                continue
            if side:
                source = swap_rows(source)
            if source not in seen:
                assert move(source, side) == row, (row, source, side)
                seen.add(source)
                queue.append((source, (side,) + path))
    return None


def cert(p):
    found = forward(p)
    if not found:
        return '  .ordered'
    q, b, (i, j, e) = found
    return f"  .source {list(q)} [{','.join('true' if x else 'false' for x in b)}] {i} {j} {e}"


def main():
    cases = list(inputs(6))
    triples = [(7,4,6,5,-2,-3,1), (7,5,4,6,-2,-3,1),
               (7,-2,3,5,4,-6,1), (7,-2,4,3,5,-6,1),
               (7,-5,-6,2,4,3,1), (7,-5,-6,3,2,4,1)]
    for p in triples:
        assert forward(p)
    text = """import Qwe.NearCheck

/-! Generated path suggestions. Only NearCheck determines legality. -/
namespace Qwe.Rauzy.Near
open Promote.Check
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
"""
    text += "private def inputs6 : List Local.Row := [\n" + ",\n".join("  " + str(list(p)) for p in cases) + "]\n\n"
    text += "private def cert6 : List Hint := [\n" + ",\n".join(cert(p) for p in cases) + "]\n\n"
    text += "def triples : List Local.Row := [\n" + ",\n".join("  " + str(list(p)) for p in triples) + "]\n\n"
    text += "private def cert7 : List Hint := [\n" + ",\n".join(cert(p) for p in triples) + "]\n\n"
    text += """private theorem eq6 : sixRows = inputs6 := by decide +kernel

theorem check6 : checkList sixRows cert6 = true := by rw [eq6]; decide +kernel

theorem counts : sixRows.Nodup ∧ sixRows.length = 175 ∧ (cert6.filter Hint.special).length = 144 := by
  rw [eq6]; decide +kernel

theorem check7 : checkList triples cert7 = true ∧ cert7.all Hint.special = true := by decide +kernel

end Qwe.Rauzy.Near
"""
    (Path(__file__).resolve().parent.parent / 'Qwe' / 'NearData.lean').write_text(text)

if __name__ == '__main__':
    main()
