"""Validate case and count files with exact standard-library arithmetic."""
from math import gcd, factorial, comb
from collections import defaultdict
from sys import argv
from pathlib import Path
import json

def require(test,reason):
 if not test:raise ValueError(reason)
def assess(k,n):
 if n<2*k or gcd(comb(n,k),factorial(k))!=1:return None
 out=[]
 for i in range(k):
  t=n-i
  for d in range(2,k+1):
   while t>1 and t%d==0:t//=d
  if t==1:out.append(i)
 return out
def controls():
 for k,n,expected in [(3,7,[1]),(4,13,[1]),(4,14,[2]),(0,0,[]),(1,2,[]),(3,6,None),
       (3,5,None),(2,5,None),(190,6617519208464295037527782616318420102084094,[94]),
       (190,6617519208464295037527782616318420102084095,[95])]:
  require(assess(k,n)==expected,(k,n,'bad control',assess(k,n)))
 for k,n,d in [(5,23,1),(6,62,1),(10,94,1),(10,95,1),(8,44,2),(28,284,9)]:
  require(len(assess(k,n))==d,(k,n))
def total(k):
 primes=[p for p in range(2,k+1) if all(p%d for d in range(2,p))]
 r=0
 for i in range(k):
  steps=1
  for p in primes:
   a=1; u=i; v=k
   while v>=p and u%p>=v%p:
    a+=1;u//=p;v//=p
   steps*=a
  r+=steps
 return r
def validate(data,ks):
 counts={}; found=defaultdict(list)
 for row in data.splitlines():
  tag,*nums=row.split()
  if tag=='case':
   k,i,x,y=map(int,nums)
   require(k in ks and x>0 and y>0 and 0<=i<k,'unexpected case')
   found[k,i+x*y].append(i)
  else:
   require(tag=='count','bad row')
   k,c=map(int,nums)
   require(k not in counts and c==total(k),'count')
   counts[k]=c
 require(sorted(counts)==ks,'coverage')
 hits=[]
 for (k,n),idx in sorted(found.items()):
  require(sorted(idx)==assess(k,n),(k,n,'positions'))
  hits.append([k,n,sorted(idx)])
 return {'counts':sorted([k,c] for k,c in counts.items()),'hits':hits}
def selftest():
 controls()
 good='case 3 1 1 6\ncount 3 8\n'
 require(validate(good,[3])['hits']==[[3,7,[1]]],'lost control')
 for bad in (good.replace('1 6','1 5'),good.replace('3 8','3 7'),good+good,good.splitlines()[0],
             good.replace('1 1 6','2 1 5'),good+'case 3 1 1 6\n'):
  try:validate(bad,[3])
  except ValueError:continue
  raise ValueError('accepted planted error')
 print('Controls and six corrupted files checked.')
if __name__=='__main__':
 selftest()
 if len(argv)>1:
  label,lo,hi,first,second,cert=argv[1:]
  ks=list(range(int(lo),int(hi)+1))
  a,b=[validate(Path(f).read_text(),ks) for f in (first,second)]
  require(a==b,'independent outputs differ')
  if ks==[190]:require(a['hits']==[[190,6617519208464295037527782616318420102084094+i,[94+i]] for i in [0,1]],'lost 190')
  if ks==list(range(1,21)):
   require(len(a['hits'])==59,'small range count')
   for k in ks:
    for n in range(2*k,5001):
     if (idx:=assess(k,n)):require([k,n,idx] in a['hits'],(k,n,'small case'))
  if label=='create':Path(cert).write_text(json.dumps(a,indent=1)+'\n')
  elif label=='check':require(a==json.loads(Path(cert).read_text()),'certificate mismatch')
  else:raise ValueError(label)
  print(lo,hi,'candidates',sum(x[1] for x in a['counts']),'pairs',len(a['hits']))
