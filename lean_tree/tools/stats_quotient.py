import importlib.util,sys
spec=importlib.util.spec_from_file_location('v','/home/ubuntu/workproof/proofcert_v2_af3ff075/verify_proofcert_v2_full.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
for ci in [int(x) for x in sys.argv[1:]]:
 br=v.BR(open(f'/home/ubuntu/proofcertv2/core{ci}.satbin','rb').read())
 nn=br.get(32);cbits=br.get(8);np=br.get(16);ib=br.get(8)
 for _ in range(np):br.get(33)
 nodes=[]
 def rd(t):
  nodes.append(t)
  if br.get(1):
   for _ in range(br.get(7)): rd(t+(br.get(cbits),))
 rd(())
 nodeSet=set(nodes)
 attempts=direct=indirect=groups=directg=witg=0
 maxdepth=max(map(len,nodes))
 for tup in nodes:
  if len(tup)>=5:continue
  used=set(v.cused[ci]);cost=v.ccost[ci];sup=0
  for x in v.cores[ci]:sup|=x
  for x in tup:used|=v.cpb[ci][x];cost+=v.costof(v.csz[ci][x]);sup|=v.cand[ci][x]
  gd={}
  for a in range(len(v.cand[ci])):
   if a in tup:continue
   z=v.csz[ci][a]
   if cost+v.costof(z)>23 or not used.isdisjoint(v.cpb[ci][a]):continue
   attempts+=1
   child=tuple(sorted(tup+(a,)))
   if child in nodeSet:direct+=1
   else:indirect+=1
   B=v.cand[ci][a];key=(B&sup,(B&~sup).bit_count())
   gd.setdefault(key,[]).append((a,child in nodeSet))
  groups+=len(gd)
  directg+=sum(any(x[1] for x in g) for g in gd.values())
  witg+=sum(not any(x[1] for x in g) for g in gd.values())
 print(ci,'nodes',len(nodes),'depth',maxdepth,'attempts',attempts,'direct',direct,'indirect',indirect,'classes',groups,'directClasses',directg,'witClasses',witg,'compression',round(attempts/max(groups,1),2))
