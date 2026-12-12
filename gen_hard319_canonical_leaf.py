import struct,json
# parse D13MP002 entries aligned to target rows
cb=open('/tmp/d13mp002_sicm.bin','rb').read();assert cb[:8]==b'D13MP002'
rowsn,np=struct.unpack('<II',cb[8:16]);pos=16
ws=list(struct.unpack('<'+'Q'*np,cb[pos:pos+8*np]));pos+=8*np
pis={};f=open('/tmp/target_rows_sicm0001.bin','rb')
while 1:
 h=f.read(10)
 if not h:break
 gi,no=struct.unpack('<II',h[:8]);k=h[8];ms=list(struct.unpack('<'+'H'*k,f.read(2*k)))
 pi=cb[pos];pos+=1
 if pi==255:pi=cb[pos]|(cb[pos+1]<<8);pos+=2
 pis[gi]=pi

def transW(m,w):
 r=0
 for x in range(13):
  if m>>x&1:r|=1<<((w>>(5*x))&31)
 return r

def cyclic_colors(lines,pi):
 w=ws[pi];bs=[transW(m,w) for m in lines];k=len(bs)
 cov=[[0]*13 for _ in range(13)]
 for m in bs:
  vs=[x for x in range(13) if m>>x&1]
  for ai,a in enumerate(vs):
   for b in vs[ai+1:]:cov[a][b]=cov[b][a]=1
 av=[]
 for m in bs:
  a=0
  for c in range(13):
   ok=True
   for x in range(13):
    if m>>x&1:
     z=(c+13-x)%13
     if z!=x and not cov[x][z]:ok=False;break
   if ok:a|=1<<c
  av.append(a)
 ass=[]
 for i in range(k):
  used=0
  for j in range(k):
   if j!=i and len(ass)>j and ass[j]>=0 and bs[i]&bs[j]:used|=1<<ass[j]
  aa=av[i]&~used
  if not aa:raise ValueError('oracle fail')
  ass.append((aa&-aa).bit_length()-1)
 out=list(ass)
 for u in range(13):
  for v in range(u+1,13):
   p=(1<<u)|(1<<v)
   if not any((p&b)==p for b in lines):
    tp=transW(p,w);vs=[x for x in range(13) if tp>>x&1]
    out.append(sum(vs)%13)
 return out

rows=[]
p='/home/ubuntu/attachments/d76b3f5f-8456-4529-9ba0-b2622f731147/terminal_hard319_fixed89.jsonl'
for l in open(p):
 d=json.loads(l);lines=d['rows'];cs=cyclic_colors(lines,pis[d['id']])
 packed=sum(c<<(4*i) for i,c in enumerate(cs))
 rows.append((lines,packed))
base=open('/home/ubuntu/TerminalUnionMinimalBase.lean').read()
out=[base,'\nnamespace CanonicalHard319Leaf\nopen E19Split E19AtomicMask\n\n',
 'def rowPackedOK (r : List Nat × Nat) : Bool :=\n  unionColorCertificateOK 13 (completeBlocks 13 r.1) r.2\n\n']
chunk=32;nchunks=(len(rows)+chunk-1)//chunk
for ci in range(nchunks):
 part=rows[ci*chunk:(ci+1)*chunk]
 out.append(f'def rows{ci} : List (List Nat × Nat) := [\n')
 out.append(',\n'.join('  (['+','.join(map(str,ms))+'],'+str(pk)+')' for ms,pk in part))
 out.append(']\n')
 out.append('set_option maxRecDepth 10000000 in\n')
 out.append(f'theorem ok{ci} : rows{ci}.all rowPackedOK = true := by\n  decide +kernel\n\n')
out.append('def allRows : List (List Nat × Nat) :=\n  '+' ++ '.join(f'rows{i}' for i in range(nchunks))+'\n\n')
out.append('theorem shardPackedOK : allRows.all rowPackedOK = true := by\n  simp [allRows, '+', '.join(f'ok{i}' for i in range(nchunks))+']\n\n')
out.append('''theorem row_properColoring {r : List Nat × Nat} (hr : r ∈ allRows) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 r.1).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 r.1).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have hall := shardPackedOK
  rw [List.all_eq_true] at hall
  exact proper_coloring_completeBlocks_of_unionCertificateOK (hall r hr)

end CanonicalHard319Leaf
''')
s=''.join(out)
open('/home/ubuntu/CanonicalHard319ProductionLeaf.lean','w').write(s)
print('rows',len(rows),'bytes',len(s),'chunks',nchunks)
