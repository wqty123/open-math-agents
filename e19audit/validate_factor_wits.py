import sys,itertools,multiprocessing as mp,time
sys.path.insert(0,'/home/ubuntu')
from maf_witness import validate_witness,parse_blocks_line
n=13
factors=[]
for r in range(n):factors.append([tuple(sorted(((r+i)%n,(r-i)%n))) for i in range(1,7)])

def one(z):
 l,w=z
 blocks=parse_blocks_line(l)
 vals=list(map(int,w.split()))
 if not vals:return False,'empty'
 k=vals[0];m=len(blocks)
 if len(vals)!=1+m+k:return False,f'len{len(vals)}m{m}k{k}'
 cols=vals[1:1+m];perm=vals[1+m:]
 if len(set(perm))<k or any(x<0 or x>=13 for x in perm):return False,'badperm'
 covered=set()
 for b in blocks:
  for x,y in itertools.combinations(sorted(b),2):covered.add(tuple(sorted((x,y))))
 S=[set() for _ in range(k)]
 for b,c in zip(blocks,cols):S[c]|=set(b)
 matches=[]
 for c,r in enumerate(perm):
  sel=[]
  for e in factors[r]:
   if e in covered or e[0] in S[c] or e[1] in S[c]:continue
   sel.append(e)
  matches.append(sel)
 wit={'k':k,'colors':cols,'matches':matches}
 return validate_witness(blocks,wit)
if __name__=='__main__':
 lines=open(sys.argv[1]).read().strip().splitlines();wits=open(sys.argv[2]).read().strip().splitlines();print('counts',len(lines),len(wits))
 t=time.time()
 with mp.Pool(8) as p:res=p.map(one,list(zip(lines,wits)),chunksize=64)
 from collections import Counter
 print('valid',sum(x[0] for x in res),'invalid',sum(not x[0] for x in res),'time',time.time()-t,Counter(x[1] for x in res if not x[0]).most_common(5))
 print('firstbad',[i for i,x in enumerate(res) if not x[0]][:10])
