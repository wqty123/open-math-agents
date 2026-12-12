import sys,os,math
sys.set_int_max_str_digits(1000000)
exec(open('/home/ubuntu/workproof/v7bundle/verify_proofcert_v7_full.py').read().rsplit("if __name__=='__main__'",1)[0])
ROOT='/home/ubuntu/workproof/mathlib_bridge_3e033b01/mathlib_bridge/E19m'

def rev8(x):return int(f'{x:08b}'[::-1],2)
def lean_chunks(data):
 out=[]
 for off in range(0,len(data),256):
  z=0
  for i,b in enumerate(data[off:off+256]):z|=rev8(b)<<(8*i)
  out.append(z)
 return out

def pboverlap(a,b):return (a&b).bit_count()>=2

def gen(ci):
 path=f'/home/ubuntu/workproof/v10bundle/proofcertv10/core{ci}.satbin'
 data=open(path,'rb').read();bits0=len(data)*8
 br=BR(data);nn=br.get(32);cbits=br.get(8);np=br.get(16);ib=br.get(8)
 perms=[]
 for _ in range(np):
  pc=br.get(52);perms.append(tuple((pc>>(4*x))&15 for x in range(13)))
 nodes=[]
 def rd(t):
  nodes.append(t);flag=br.get(1)
  if flag:
   for _ in range(br.get(7)):
    idx=br.get(cbits);rd(t+(idx,))
 rd(())
 assert len(nodes)==nn
 trieend=br.pos;nodeSet=set(nodes)
 # compute saturation end
 pos=[]
 for tup in nodes:
  if len(tup)>=5:continue
  used=set(cused[ci]);cost=ccost[ci]
  for x in tup:used|=cpb[ci][x];cost+=costof(csz[ci][x])
  for a in range(len(cand[ci])):
   if a in tup:continue
   z=csz[ci][a]
   if cost+costof(z)>23 or not used.isdisjoint(cpb[ci][a]):continue
   child=tuple(sorted(tup+(a,)))
   if child not in nodeSet:br.get(ib)
 satend=br.pos
 # data chunks
 chunks=lean_chunks(data)
 body='import E19m.BS\n\nnamespace E19BS\n\ndef data10_'+str(ci)+' : List ℕ := [\n'
 body+=',\n'.join('  '+hex(x) for x in chunks)
 body+=f'\n]\n\ndef totalBits10_{ci} : ℕ := {bits0}\n\nend E19BS\n'
 open(f'{ROOT}/V10Data{ci}.lean','w').write(body)
 # packed trie
 idof={tuple(sorted(t)):i for i,t in enumerate(nodes)}
 children=[[] for _ in nodes]
 for t in nodes:
  if not t:continue
  st=tuple(sorted(t));children[idof[st[:-1]]].append((st[-1],idof[st]))
 for x in children:x.sort()
 off=[];ents=[]
 for ch in children:off.append((len(ents),len(ch)));ents.extend(ch)
 H=E=0
 for i,(o,l) in enumerate(off):H|=(o|(l<<14))<<(24*i)
 for i,(d,t) in enumerate(ents):E|=(d|(t<<10))<<(24*i)
 clen=len(cand[ci])
 CM=0
 for i,m in enumerate(cand[ci]):CM|=m<<(13*i)
 CV=0
 for i,m in enumerate(cand[ci]):
  vs=[x for x in range(13) if (m>>x)&1]
  ent=(len(vs)<<20)|sum(v<<(4*j) for j,v in enumerate(vs))
  CV|=ent<<(24*i)
 order=sorted((m,i) for i,m in enumerate(cand[ci]));CT=0
 for j,(m,i) in enumerate(order):CT|=((m)|(i<<13))<<(24*j)
 PL=0
 for i,p in enumerate(perms):PL|=sum(p[x]<<(4*x) for x in range(13))<<(52*i)
 rows=[]
 for b in cand[ci]:
  z=0
  for i,x in enumerate(cand[ci]):
   if pboverlap(b,x):z|=1<<i
  rows.append(z)
 FT=0
 for i,z in enumerate(rows):FT|=z<<(clen*i)
 def pairid(u,v):return u*12-(u*(u-1))//2+(v-u-1)
 PT=0
 for u in range(12):
  for v in range(u+1,13):
   z=0
   for i,x in enumerate(cand[ci]):
    if (x>>u)&1 and (x>>v)&1:z|=1<<i
   PT|=z<<(pairid(u,v)*clen)
 ALL=(1<<clen)-1;CF=0
 for b in cores[ci]:
  for i,x in enumerate(cand[ci]):
   if pboverlap(b,x):CF|=1<<i
 def sm(sz):
  z=0
  for i,x in enumerate(cand[ci]):
   if x.bit_count()==sz:z|=1<<i
  return z
 vals={
  f'candM{ci}':CM,f'candV{ci}':CV,f'candT{ci}':CT,f'permlib{ci}':PL,f'headers{ci}':H,f'entries{ci}':E,
  f'ftabM{ci}':FT,f'pairT{ci}':PT,f'allMask{ci}':ALL,f'coreForbid{ci}':CF,
  f'm3Mask{ci}':sm(3),f'm4Mask{ci}':sm(4),f'm5Mask{ci}':sm(5)
 }
 body='import E19m.PackedStatic\n\nnamespace E19PackedStatic\n\n'
 body+=f'def coreMasks{ci} : List ℕ := {list(cores[ci])}\ndef coreVerts{ci} : List (List ℕ) := {[[x for x in range(13) if (m>>x)&1] for m in cores[ci]]}\ndef candLen{ci} : ℕ := {clen}\ndef ftabWidth{ci} : ℕ := {clen}\ndef coreCost{ci} : ℕ := {sum(costof(x.bit_count()) for x in cores[ci])}\n'
 for k,v in vals.items():body+=f'def {k} : ℕ := {hex(v)}\n'
 body+='\nend E19PackedStatic\n'
 open(f'{ROOT}/PackedStatic{ci}.lean','w').write(body)
 print(ci,'nodes',nn,'np',np,'ib',ib,'trieend',trieend,'satend',satend,'clen',clen)
if __name__=='__main__':
 for ci in map(int,sys.argv[1:]):gen(ci)
