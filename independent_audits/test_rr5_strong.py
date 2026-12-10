# test fixed round-robin factors 0..4 with permutation assignments for strong demand
exec(open('/tmp/test_roundrobin_strong.py').read().split('def scan')[0])
from itertools import permutations
from collections import Counter
import sys
cnt=Counter();num=0
for ms in parse('/home/ubuntu/biglines_K5_d11.txt'):
 sup,pairs,pd,rep,forb=setup(ms)
 if len(sup)!=13:continue
 hi=[v for v in sup if pd[v]>=8];cls=[rep[v] for v in hi]
 if not(1 in cls and any(x>=2 for x in cls)):continue
 num+=1
 if num>200:break
 demand={v:max(0,pd[v]-7) for v in sup};pairset=set(pairs)
 incfac=[]
 for fi in range(5):
  for c in range(5):pass
 ok=False;tried=0;good=0
 for cs in permutations(range(5),5):
  tried+=1;inc=Counter()
  for fi,c in enumerate(cs):
   for x,y in FS[fi]:
    e=tuple(sorted((x,y)))
    if e in pairset and c not in forb[x] and c not in forb[y]:inc[x]+=1;inc[y]+=1
  if all(inc[v]>=demand[v] for v in sup):ok=True;good+=1;break
 cnt['ok' if ok else 'fail']+=1
print(cnt)
