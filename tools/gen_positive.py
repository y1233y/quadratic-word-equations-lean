"""Generate positive switch witnesses for PositiveSwitch.lean."""
from itertools import combinations
from functools import lru_cache
def sw(u,v):
 for i,j in combinations(range(len(u)),2):
  x,y=u[i],u[j]
  k,l=v.index(x),v.index(y)
  if k<l:yield u[:i]+u[j:]+u[i:j],v[:k]+v[l:]+v[k:l],(x,y)
def run(u,v):
 p={u[0]:()}; f={(u,v):()}; queue=[(u,v)]
 for a,b in queue:
  if len(p)>=len(u)-int(v[0]!=u[0]):return p
  for c,d,e in sw(a,b):
   if (c,d) in f:continue
   f[c,d]=f[a,b]+(e,)
   queue.append((c,d))
   if c[0] not in p:p[c[0]]=f[c,d]
 return p
def pat(v):
 n=len(v)
 for x in range(n):
  neighb={y for y in range(n) if (x<y)!=(v[x]<v[y])}
  if not neighb:continue
  for y,z in combinations(sorted(set(range(n))-neighb-{x}),2):
   if v[y]>v[z]:return True
 return False

from pathlib import Path
def ordered(n):
 if n==0:return [()]
 return [v[:i]+(n-1,)+v[i:] for v in ordered(n-1) for i in range(n)]
def code(route):
 r=0
 for i,j in reversed(route):r=r*64+i+1+(j+1)*8
 return r
def certify(v):
 if not pat(v):return []
 u=tuple(range(len(v)))
 paths=run(u,v)
 for x in u:
  if v[0]!=0 and x==v[v.index(0)-1]:continue
  assert x in paths and len(paths[x])<=4
 return [code(paths.get(x,())) for x in u]
def tree(a,op):
 if len(a)==1:return a[0]
 i=len(a)//2
 l,r=tree(a[:i],op),tree(a[i:],op)
 return f'(merge {l} {r})' if op else f'({l} ++ {r})'
root=Path(__file__).resolve().parent.parent/'Qwe'
hdr="""namespace Qwe.Rauzy.Plain.Check
open Entry Local
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 50000000
"""
end="end Qwe.Rauzy.Plain.Check\n"
allparts=[]
imports=[]
proofs=[]
for k in range(8):
 src="import Qwe.PositiveSwitch\n"+hdr
 names=[]
 for j in range(k*3,k*3+3):
  # Each of the 24 base permutations expands to 5*6*7 larger ones.
  base=list(x+1 for x in ordered(4)[j])
  batch=ordered(7)[j*210:(j+1)*210]
  txt=',\n'.join(str(certify(v)).replace(' ','') for v in batch)
  src+=f"""
def part{j} := ((([{base}] : List Row).flatMap (insertions 5)).flatMap (insertions 6)).flatMap (insertions 7)
private def cert{j} : List Row := [
{txt}]
theorem piece{j} : Covers (indices 7) part{j} := by
  apply checked (cs := cert{j})
  decide +kernel
"""
  allparts.append(f'part{j}')
  proofs.append(f'piece{j}')
 filename=f'PositiveTest{k}'
 imports.append('import Qwe.'+filename)
 (root/(filename+'.lean')).write_text(src+end)
src='\n'.join(imports)+'\n'+hdr
for n in range(7):
 parts=[]
 claims=[]
 for j in range(0,len(ordered(n)),180):
  batch=ordered(n)[j:j+180]
  txt=',\n'.join(str(certify(v)).replace(' ','') for v in batch)
  tag=f'{n}_{j}'
  src+=f"""
private def bit{tag} := ((orders {n}).drop {j}).take 180
private def data{tag} : List Row := [
{txt}]
private theorem check{tag} : Covers (indices {n}) bit{tag} := by
  apply checked (cs := data{tag})
  decide +kernel
"""
  parts.append('bit'+tag)
  claims.append('check'+tag)
 src+=f"""
theorem all{n} : Covers (indices {n}) (orders {n}) := by
  rw [show orders {n} = {tree(parts,False)} by decide +kernel]
  exact {tree(claims,True)}
"""
src+=f"""
theorem all7 : Covers (indices 7) (orders 7) := by
  rw [show orders 7 = {tree(allparts,False)} by decide +kernel]
  exact {tree(proofs,True)}

theorem all_small {{n : Nat}} (le : n ≤ 7) : Covers (indices n) (orders n) := by
  have : {' ∨ '.join('n = '+str(i) for i in range(8))} := by omega
  rcases this with {'|'.join(['rfl']*8)}
"""
for i in range(8):src+=f'  · exact all{i}\n'
(root/'PositiveChecks.lean').write_text(src+end)
