"""Numbered-point witness search shared by the Appendix A.2 generators.

Adapted from qwe_np/check_fixed.py in the manuscript project. The search
is optional. All orbit closures, moves, incidence labels and overlaps
are checked again in Lean, without loading these Python definitions.
"""
from collections import defaultdict
from itertools import combinations
from functools import lru_cache


def matching(n,edges):
    res = [-1]*n
    for x,y in edges:
        assert 0<=x<n and 0<=y<n and x!=y and res[x]==res[y]==-1
        res[x],res[y] = y,x
    assert min(res)>=0
    return tuple(res)


@lru_cache(None)
def board(shape):
    def edges(bit):
        offset = 0
        for l in shape:
            for j in range(bit,2*l,2):
                yield offset+j,offset+(j+1)%(2*l)
            offset += 2*l
    return tuple(matching(2*sum(shape),edges(i)) for i in (0,1))


def other(l,a):
    b,h = l[0],l[a]
    assert a and h and a!=b
    r = list(l)
    r[0],r[b],r[h],r[a] = a,h,b,0
    return tuple(r)


def step(c,s,bit):
    """0 for lower row losing, 1 for upper row losing."""
    l,a = s
    if bit==1:
        x = l[c[0][a]]
        return (l,x) if x else None
    r = other(l,a)
    y = r[c[1][l[0]]]
    return (other(r,y),a) if y else None


def read(c,s,ports=False):
    l,a = s
    b,h = l[0],l[a]
    r = other(l,a)
    def path(f,g,first):
        x = h
        y = first
        row = []
        for j in range(len(l)//2):
            if not y:
                return None
            row.append((x,y))
            x = f[y]
            if not x:
                if len(row)==len(l)//2:
                    return tuple(row)
                return None
            y = g[x]
        return None
    top = path(c[0],r,a)
    bottom = path(c[1],l,b)
    if not top or not bottom:
        return None
    if ports:
        return top,bottom
    names = {}
    for j,(x,y) in enumerate(top,1):
        names[x,y],names[y,x] = j,-j
    return tuple(names[z] for z in bottom)


def parity(c,s):
    def inv(t):
        return sum(x>y for x,y in combinations(t,2))
    p = read(c,s)
    num = inv(tuple(map(abs,p)))+sum(x<0 for x in p)
    for f,row in zip(c,read(c,s,True)):
        num += inv([min(y,f[y]) for x,y in row])
    return num%2


def irred(p):
    assert p
    pref = set()
    for i,x in enumerate(p[:-1],1):
        pref.add(abs(x))
        if pref==set(range(1,i+1)):
            return False
    return True


def state(n,a,pairs):
    return matching(2*n,pairs),a


P = state(4,7,[(0,1),(2,6),(3,5),(4,7)])


def orbit(c,seed):
    todo = [seed]
    reached = {seed}
    for s in todo:
        for bit in range(2):
            v=step(c,s,bit)
            if v and v not in reached:
                reached.add(v)
                todo.append(v)
    return reached


def matchings(values):
    if not values:
        yield ()
    else:
        for j,y in enumerate(values[1:],1):
            for t in matchings(values[1:j]+values[j+1:]):
                yield ((values[0],y),)+t


def view(c,pairs):
    """Alternating walks through erased vertex pairs. Return canonical
    order(s) on the small board, and the slots of each erased pair.
    """
    hidden = {x:y for a,b in pairs for x,y in ((a,b),(b,a))}
    assert len(hidden)==2*len(pairs)
    visited = set()
    slots = defaultdict(list)
    sequence = []
    shape = []
    for start in range(len(c[0])):
        if start in hidden or start in visited:
            continue
        u = start
        count = 0
        while True:
            visited.add(u)
            sequence.append(u)
            f = c[count%2]
            count+=1
            u = f[u]
            while u in hidden:
                z = hidden[u]
                slots[min(u,z)].append(count)
                u = f[z]
            if u==start:
                break
            assert u not in visited
        assert count%2==0
        shape.append(count//2)
    if len(slots)!=len(pairs) or any(len(t)!=2 for t in slots.values()):
        return None,None,None
    return tuple(shape),tuple(sequence),dict(slots)


def embed(seed,order,es):
    l,a=seed
    old=[(order[x],order[y]) for x,y in enumerate(l) if x<y]
    return state(len(l)//2+len(es),order[a],old+list(es))


def reduced(s,order):
    l,a=s
    return tuple(order.index(l[x]) for x in order),order.index(a)


def local(order,e):
    return tuple(sorted((order.index(e[0]),order.index(e[1]))))


def global_pair(order,e):
    return tuple(sorted((order[e[0]],order[e[1]])))


def partition(keys,groups):
    roots = {x:x for x in keys}
    def find(x):
        while x!=roots[x]:
            roots[x]=roots[roots[x]]
            x=roots[x]
        return x
    for g in groups:
        for x in g[1:]:
            roots[find(x)]=find(g[0])
    result = defaultdict(list)
    for x in roots:
        result[find(x)].append(x)
    return sorted(result.values(),key=lambda g:(len(g),g[0]))


def extensions(shape):
    c=board(shape)
    n=sum(shape)
    for pts in combinations(range(1,2*n),2*(n-4)):
        for es in matchings(pts):
            small,order,slots=view(c,es)
            if small==(4,):
                s=embed(P,order,es)
                if irred(read(c,s)):
                    yield es,s,slots


def eligible(shape,es):
    return not set((1,2*shape[0]-1)).intersection(x for e in es for x in e)


def classes(shape,small):
    c=board(shape)
    sdict = {}
    relation = defaultdict(list)
    info = {}
    for es,s,slots in extensions(shape):
        sdict[es]=s
        twist = False
        for e in es:
            hidden = tuple(f for f in es if f!=e)
            sh,order,_ = view(c,hidden)
            assert sh and sum(sh)==5
            twist |= sh==(5,)
            pair=local(order,e)
            if (sh,pair) in small:
                relation[hidden,small[sh,pair]].append(es)
        info[es]=twist,eligible(shape,es),all(abs(a-b)==3 for a,b in slots.values())
    groups=partition(sdict,relation.values())
    return sdict,info,groups


ANCHORS = (
    ((1,3),(2,5),(6,12)),
    ((1,3),(2,8),(5,11)),
    ((1,4),(2,7),(10,12)),
    ((1,5),(2,12),(6,13)),
    ((1,9),(3,13),(4,10)),
    ((1,3),(2,5),(7,13)),
    ((1,3),(6,11),(8,13)),
    ((1,5),(3,8),(4,13)),
    ((1,6),(3,9),(10,12)),
    ((1,11),(3,13),(8,12)),
)
