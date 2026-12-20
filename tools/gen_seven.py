"""Generate reversible path and kernel witnesses for seven names.
Run with Python 3.9+ alongside gen_five_six.py.
The Lean kernel checks all paths against the input rows enumerated in Lean.
"""
from gen_five_six import orders, signs, shapes, kernel, move
from collections import deque
from pathlib import Path

def rev(p):
    return tuple(p.index(i)+1 if i in p else -p.index(-i)-1 for i in range(1,8))
def pred(p,b):
    a=rev(p) if b else p
    if 1 in a:
        k=a.index(1)-1
        if k<0:return None
        z=(a[k],)+a[:k]+a[k+1:]
    else:
        k=a.index(-1)+1
        if k>=len(a):return None
        z=(-a[k],)+a[:k]+a[k+1:]
    q=rev(z) if b else z
    if abs(q[0])==1:return None
    assert move(q,b)==p,(p,b,q,move(q,b))
    return q
def bfs(s,step):
    seen={s:()}
    todo=deque([s])
    while todo:
        p=todo.popleft()
        for b in (False,True):
            q=step(p,b)
            if q and q not in seen:
                seen[q]=seen[p]+(b,)
                todo.append(q)
    return seen

def code(steps):
    x = 1
    for b in reversed(steps):
        x = 2*x + b
    return x

def merge_tree(xs, op):
    if len(xs) == 1: return xs[0]
    n = len(xs)//2
    return op(merge_tree(xs[:n], op), merge_tree(xs[n:], op))

def part(xs): return merge_tree(xs, lambda x,y:f'({x} ++ {y})')
def merge(xs): return merge_tree(xs, lambda x,y:f'(merge {x} {y})')

def write_batch(root, h, src):
    # Keep each kernel session well below the memory used by the earlier
    # checks. The public portions and their merge trees are unchanged.
    if h in [0, 1, 2, 3, 4, 5, 6]:
        first = src.index("private def cert")
        middle = src.index(f"private def cert{15*h+7} :")
        start = src[:middle].replace("private theorem pass", "theorem pass")
        tag = f"SevenPart{h}Start"
        (root/f"{tag}.lean").write_text(start+"end Qwe.Rauzy.Seven\n")
        src = f"import Qwe.{tag}\n"+src[:first]+src[middle:]
    (root/f"SevenPart{h}.lean").write_text(src)

def main():
    reps=[(7,-5,-6,-4,3,2,1),(7,-5,-6,4,-3,2,1)]
    paths=[(bfs(p,move),bfs(p,pred)) for p in reps]
    root=Path(__file__).resolve().parent.parent / 'Qwe'
    perm=orders(5)
    assert len(perm)==120
    total=[0,0,0]
    for h in range(8):
        src='''import Qwe.SevenCheck

/-! Encoded witnesses. Qwe.SevenCheck independently enumerates the inputs. -/
namespace Qwe.Rauzy.Seven
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

'''
        seq=[]
        proofs=[]
        group=[0,0,0]
        step = 1 if h < 7 else 3
        for j in range(h*15,h*15+15,step):
            seq.append(f'(part {j} {step})')
            proofs.append(f'pass{j}')
            cs=[]
            for v in perm[j:j+step]:
                for m in signs([x+1 for x in v]):
                    p=(7,)+m+(1,)
                    if not any(shapes(p)):continue
                    k=kernel(p,range(1,8))
                    if k:
                        cs.append((2,sum(1<<x for x in k),0))
                        continue
                    which=[i for i,(g,r) in enumerate(paths) if p in g and p in r]
                    assert len(which)==1
                    i=which[0]
                    g,r=paths[i]
                    assert len(g[p])<=36 and len(r[p])<=36
                    cs.append((i,code(r[p][::-1]),code(g[p])))
            a,b,k=counts=[sum(c[0]==i for c in cs) for i in range(3)]
            group=[i+j for i,j in zip(group,counts)]
            data=',\n  '.join(', '.join(str(x) for x in cs[i:i+4]) for i in range(0,len(cs),4))
            src+=f'''private def cert{j} : List Cert := [
  {data}]

private theorem pass{j} : Checked (part {j} {step}) {a} {b} {k} := by
  apply checked (cs := cert{j})
  decide +kernel

'''
        a,b,k=group
        src+=f'''def portion{h} := {part(seq)}
theorem covered{h} : Checked portion{h} {a} {b} {k} := {merge(proofs)}
end Qwe.Rauzy.Seven
'''
        print(h,group,flush=True)
        write_batch(root, h, src)
        total=[i+j for i,j in zip(total,group)]
    print(total)
    assert total==[412,476,1406]
    src=''.join(f'import Qwe.SevenPart{i}\n' for i in range(8))
    src+=f'''
namespace Qwe.Rauzy.Seven

theorem partition : Entry.orders 5 = {part([f'portion{i}' for i in range(8)])} := by
  decide +kernel

theorem coverage : Checked (Entry.orders 5) 412 476 1406 := by
  rw [partition]
  exact {merge([f'covered{i}' for i in range(8)])}

end Qwe.Rauzy.Seven
'''
    (root/'SevenData.lean').write_text(src)

if __name__=='__main__':
    main()
