"""Generate Lean CRT input using integer dynamic programming. No dependence on search results.
The output carries the Lean module-system header and the `_thm` backing names of the three
theorems that Solution.lean declares with their public names."""
from math import prod
from sys import argv
from fractions import Fraction
def cuts(k):
 for p in range(2,k+1):
  if any(p%d==0 for d in range(2,p)):continue
  q=p;e=1
  while True:
   yield (p,e,q,q-k%q)
   if q>k:break
   e+=1;q*=p
def selection(k,B):
 # Minimum number of final paths for step > B. Retain Pareto frontier by step size.
 states=[(1,1,())]
 for p in range(2,k+1):
  cs=[c for c in cuts(k) if c[0]==p and c[3]<=60 and c[3]!=c[2]]
  if not cs: continue
  new=states+[(a*c[3],w*c[2],s+(c,)) for a,w,s in states if w<=B for c in cs]
  states=[];current=0
  for a,w,s in sorted(new,key=lambda z:(z[0],-z[1])):
   if w<=current:continue
   states.append((a,w,s));current=w
   if w>B:break
 a,w,s=states[-1]
 if w<=B:raise ValueError((k,B))
 return a,w,sorted(s,key=lambda c:c[3])
def data(k,B):
 a,w,s=selection(k,B)
 d=1;rows=[0];seq=[]
 for p,e,q,r in s:
  u=pow(d,-1,q)
  seq.append((p,e,u))
  rows=[t+d*((j-t)*u%q) for t in rows for j in range(r)]
  d*=q
 rem=[t for t in rows if k<=t<=B];rest=[]
 while rem:
  c=min(cuts(k),key=lambda c:sum(t%c[2]<c[3] for t in rem))
  v=[t for t in rem if t%c[2]<c[3]]
  if len(v)==len(rem):raise ValueError((k,min(v)))
  rest.append((c[0],c[1],0));rem=v
 return a,seq,rest
def lean(cs):
 return '['+', '.join('⟨%s,%s,%s⟩'%c for c in cs)+']'
if __name__=='__main__':
 lo,hi,B=map(int,argv[1:])
 print('module\n\npublic import Bounded.Core\n\n@[expose] public section\n\nnamespace Local1093\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n')
 for k in range(lo,hi+1):
  a,s,r=data(k,B)
  print(f'-- {a} residue paths\ntheorem bound{k} {{n : ℕ}} (h : 2*{k} ≤ n) (g : Good {k} n) : {B} < n-{k} :=')
  print(f'  cleared (cs := {lean(s)}) (last := {lean(r)}) (by decide +kernel) h g\n')
 print(f'theorem bounded_thm {{k n : ℕ}} (lo : {lo} ≤ k) (hi : k ≤ {hi}) (h : 2*k ≤ n) (g : Good k n) : {B} < n-k := by')
 print('  have hc : '+' ∨ '.join('k = '+str(k) for k in range(lo,hi+1))+' := by omega')
 print('  rcases hc with '+' | '.join(['rfl']*(hi-lo+1)))
 for k in range(lo,hi+1):print(f'  · exact bound{k} h g')
 print(f'''
theorem exclusion_thm {{k n : ℕ}} (lo : {lo} ≤ k) (hi : k ≤ {hi}) (hb : n ≤ k + {B}) :
    (k,n) ∉ Target := by
  intro ht
  have hh := bounded_thm lo hi ht.1 ht.2.2
  omega

theorem excludedPositions_thm {{k n i : ℕ}} (lo : {lo} ≤ k) (hi : k ≤ {hi})
    (hn : 2*k ≤ n) (hg : Good k n) (hi' : i < k) (hc : cap k i ≤ {B}) :
    n-i ∉ Nat.smoothNumbers (k+1) := by
  intro hs
  have hd := (smooth_iff (by omega) hg hi').mp hs
  have hp : 0 < cap k i := Nat.mul_pos (Nat.choose_pos hi'.le) (by omega)
  have := Nat.le_of_dvd hp hd
  have := bounded_thm lo hi hn hg
  omega
end Local1093\n\nend''')
