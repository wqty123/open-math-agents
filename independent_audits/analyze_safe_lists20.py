import json
rows=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':rows.append([int(x) for x in p[2:13]])

def analyze(row,lab):
 ms=rows[row]
 tri=[[v for v in range(13) if m>>v&1] for m in ms]
 inv={a:v for v,a in enumerate(lab)}
 N=[set([v]) for v in range(13)]
 inc=[0]*13
 for T in tri:
  for v in T:inc[v]+=1;N[v].update(T)
 S=[]
 for v in range(13):S.append(sorted({(lab[v]+lab[y])%13 for y in N[v]}))
 lists=[]
 for T in tri:lists.append(sorted(set.intersection(*(set(S[v]) for v in T))))
 adj=[set() for _ in tri]
 for i in range(11):
  for j in range(i+1,11):
   if ms[i]&ms[j]:adj[i].add(j);adj[j].add(i)
 # backtracking choose most constrained dynamic
 assign=[None]*11
 def bt():
  if all(x is not None for x in assign):return True
  cand=[]
  for i in range(11):
   if assign[i] is None:
    av=[c for c in lists[i] if all(assign[j]!=c for j in adj[i] if assign[j] is not None)]
    cand.append((len(av),i,av))
  if not cand:return False
  _,i,av=min(cand)
  if not av:return False
  for c in av:
   assign[i]=c
   if bt():return True
   assign[i]=None
  return False
 colorable=bt()
 # classify chosen color: internal pair sum or not, self fixed for any vertex, all-external
 pairsets=[]
 for i,T in enumerate(tri):
  ps={(lab[T[a]]+lab[T[b]])%13 for a in range(3) for b in range(a+1,3)}
  pairsets.append(ps)
 chosen=None
 if colorable:
  chosen=[]
  for i,c in enumerate(assign):
   T=tri[i]
   kind='internal' if c in pairsets[i] else 'external'
   chosen.append((i,c,kind,T,lists[i]))
 return dict(row=row,inc=inc,Nsizes=[len(x)-1 for x in N],S=S,lists=lists,adjdeg=[len(a) for a in adj],colorable=colorable,chosen=chosen,pairsets=[sorted(x) for x in pairsets])

out=[]
for line in open('/tmp/loop_labels_first20.jsonl'):
 rec=json.loads(line)
 if rec['code']<0:continue
 out.append(analyze(rec['row'],rec['label']))

print('colorable',sum(x['colorable'] for x in out),'/',len(out))
for x in out:
 sizes=[len(z) for z in x['lists']]
 print('row',x['row'],'sizes',sizes,'hist',{k:sizes.count(k) for k in sorted(set(sizes))},'colorable',x['colorable'])
 print(' lists',x['lists'])
 print(' chosen',x['chosen'])
 print(' inc',x['inc'],'Ssizes',[len(s) for s in x['S']],'pairsets',x['pairsets'])
json.dump(out,open('/tmp/safe_analysis20.json','w'))
