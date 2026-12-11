# Generate exact general colored matching witnesses for q3 exception rows.
exec(open('/home/ubuntu/exact_colored_matching.py').read().split("if __name__")[0])
import json,random

def randcol(bs,seed):
 rng=random.Random(seed);order=list(range(len(bs)));rng.shuffle(order);a={}
 def bt(pos):
  if pos==len(order):return True
  i=order[pos];used={a[j] for j in a if bs[i]&bs[j]}
  opts=[c for c in range(5) if c not in used];rng.shuffle(opts)
  for c in opts:
   a[i]=c
   if bt(pos+1):return True
   del a[i]
  return False
 return a if bt(0) else None

def witness_for(line,try_random=10):
 bs,edges,gd,rep,inc,adj=data(parse(line));demand=[max(0,gd[v]-7) for v in range(13)]
 high={v for v in range(13) if demand[v]>0};A=sorted(v for v in high if rep[v]==1)
 cols=[color5(bs)]+[randcol(bs,s) for s in range(try_random)]
 for ci,col in enumerate(cols):
  if col is None:continue
  forb=[set() for _ in range(13)]
  for bi,bl in enumerate(bs):
   for x in bl:forb[x].add(col[bi])
  w=solve_general_extract(13,edges,forb,rep,high)
  if w:
   return {'row':line,'A':A,'coloring':[col[i] for i in range(len(bs))],'colorindex':ci-1 if ci else 'lex','edges':[{'edge_index':ei,'u':u,'v':v,'color':c} for ei,u,v,c in w]}
 return {'row':line,'A':A,'witness':None}
lines=[
# three adj2 canonical scan failures (third is unique geometric badB row)
'11 1fff 7 25 98 140 266 1538 146 2088 2177 4116 4168',
'11 1fff 7 25 98 392 672 1057 1034 6152 44 304 196',
'11 1fff 7 25 98 161 266 1552 6656 146 321 304 84',
# seven adj0 rows
'11 1fff 7 25 98 168 769 386 580 656 7168 193 522',
'11 1fff 7 25 98 161 266 524 84 577 200 7168 388',
'11 1fff 7 25 98 161 266 3584 76 146 4288 321 4136',
'11 1fff 7 25 98 161 266 3584 76 146 4136 4161 304',
'11 1fff 7 25 98 161 266 3584 76 146 4136 4356 52',
'11 1fff 7 25 98 161 266 3584 76 4232 148 4161 448',
'11 1fff 7 25 97 896 3073 42 5122 82 6152 1044 1096']
out=[]
for line in lines:
 z=witness_for(line);out.append(z);print(line,'ok',z.get('edges') is not None,'colorindex',z.get('colorindex'))
open('/home/ubuntu/q3_exception_witnesses.json','w').write(json.dumps(out,indent=2))
print('wrote',sum(1 for x in out if x.get('edges')),'/',len(out))
