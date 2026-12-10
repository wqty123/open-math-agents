exec(open('/tmp/greedy_lowcolor_test.py').read().split('path=sys.argv')[0])
from collections import Counter
import random,sys

def greedy_uncolored(pairs,sup,pd,seed=0,tries=50):
 demand={v:max(0,pd[v]-7) for v in sup}
 best=None
 for t in range(tries):
  random.seed(seed+t)
  inc=Counter();sel=[]
  order=[e for e in pairs if demand[e[0]] or demand[e[1]]]
  random.shuffle(order)
  # repeated greedy passes add any edge whose addition does not exceed cap3 and helps a deficient endpoint
  for pas in range(4):
   for x,y in order:
    if tuple(sorted((x,y))) in [tuple(sorted(z)) for z in sel]:continue
    if inc[x]>=3 or inc[y]>=3:continue
    if inc[x]<demand[x] or inc[y]<demand[y]:
     sel.append((x,y));inc[x]+=1;inc[y]+=1
  fail=[v for v in sup if inc[v]<demand[v]]
  score=len(fail)
  if best is None or score<best[0]:best=(score,sel,inc,fail)
  if score==0:return True,sel,inc
 return False,best[1],best[2]

def scan(path,lim):
 cnt=Counter();ex=[];num=0
 for ms in parse(path):
  sup,pairs,pd,rep,forb=setup(ms)
  if len(sup)!=13:continue
  hi=[v for v in sup if pd[v]>=8];cls=[rep[v] for v in hi]
  if not(1 in cls and any(x>=2 for x in cls)):continue
  num+=1
  if num>lim:break
  ok,sel,inc=greedy_uncolored(pairs,sup,pd,num)
  cnt['ok' if ok else 'fail']+=1
  if not ok and len(ex)<3:
   dem={v:max(0,pd[v]-7) for v in sup}
   ex.append((ms,dict(pd),dem,inc))
 print(cnt,'examples',ex[:1])
scan(sys.argv[1] if len(sys.argv)>1 else '/home/ubuntu/biglines_K5_d11.txt',int(sys.argv[2]) if len(sys.argv)>2 else 1000)
