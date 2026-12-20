"""Expand a path in the certified forest to a word of winning rows.
The five-name path is lifted one move at a time. No search on the
larger graph is used. The generated witnesses are checked again by Lean.
"""
from functools import lru_cache
from collections import deque
from gen_paper_exchange import address, edge, fixed, forest, ordered, shape


@lru_cache(None)
def shortest(c, a, b):
    todo = deque([(a, ())])
    seen = {a}
    while todo:
        x, word = todo.popleft()
        if x == b:
            return word
        for bit in (0, 1):
            y = fixed.step(c, x, bit)
            if y and y not in seen:
                todo.append((y, word + (bit,)))
                seen.add(y)
    raise ValueError((a, b))


@lru_cache(None)
def states(n, k):
    return {es: s for es, s, _ in fixed.extensions(shape(n, k))}


def decode(e):
    return e % 16, e // 16


def chain(n, k, es):
    table = forest(n, k)[1]
    while True:
        yield es
        code = table[address(es)]
        if code < 4:
            break
        a, b = decode((code >> 8) % 256), decode(code >> 16)
        es = tuple(sorted(set(es) - {a} | {b}))


def exchange(n, k, es, fs):
    c = fixed.board(shape(n, k))
    hidden = tuple(sorted(set(es) & set(fs)))
    assert len(hidden) == n - 5
    sh, order, _ = fixed.view(c, hidden)
    small = fixed.board(sh)
    x, y = states(n, k)[es], states(n, k)[fs]
    a, b = fixed.reduced(x, order), fixed.reduced(y, order)
    word = []
    for bit in shortest(small, a, b):
        a = fixed.step(small, a, bit)
        goal = fixed.embed(a, order, hidden)
        for _ in range(1+len(hidden)):
            x = fixed.step(c, x, bit)
            word.append(bit)
            if x == goal:
                break
        assert x == goal
    assert x == y
    return tuple(word)


def walk(n, k, seq):
    return tuple(b for u, v in zip(seq, seq[1:]) for b in exchange(n, k, u, v))
