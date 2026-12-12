import struct,lzma,sys
W=int(sys.argv[1]) if len(sys.argv)>1 else 32
outpath=sys.argv[2]
rows=[]
with open('/tmp/target_rows_sicm0001.bin','rb') as f:
 for _ in range(W):
  h=f.read(10)
  if not h:break
  gi,tno,k,res=struct.unpack('<IIBB',h)
  ms=struct.unpack('<'+'H'*k,f.read(2*k))
  rows.append((gi,tno,k,list(ms)))
data=lzma.decompress(open('/tmp/target_color_certificates_ranked_u64.bin.xz','rb').read())
perms=[int(x.strip(),16) for x in open('/tmp/ranked_cyclic_perms_hex.txt') if x.strip()]
lanes=[]
for gi,tno,k,ms in rows[:W]:
 cert=struct.unpack_from('<Q',data,8*tno)[0]
 pi=cert&511;pw=perms[pi]
 p=[(pw>>(4*x))&15 for x in range(13)]
 cols=[(cert>>(9+4*i))&15 for i in range(k)]
 raw=ms+[0]*(11-len(ms));cols=cols+[0]*(11-len(cols))
 lanes.append((raw,cols,p))
rawp=[]
for s in range(11):rawp.append([sum((((lanes[l][0][s]>>v)&1)<<l) for l in range(W)) for v in range(13)])
cp=[]
for s in range(11):cp.append([sum((((lanes[l][1][s]>>b)&1)<<l) for l in range(W)) for b in range(4)])
pd=[]
for x in range(13):pd.append([sum((((lanes[l][2][x]>>b)&1)<<l) for l in range(W)) for b in range(4)])
out=[]
out.append('import BitplaneCyclicColoringCompute\n\nnamespace CycRawPlaneW\nopen BitplaneCyclicColoringCompute\n\n')
out.append('def width : Nat := '+str(W)+'\ndef full : Nat := '+hex((1<<W)-1)+'\n\n')
def emit(name,xs):
 out.append('def '+name+' : List (List Nat) := [')
 out.append(',\n'.join('['+','.join(hex(x) for x in pl)+']' for pl in xs))
 out.append(']\n\n')
emit('rawBigPlanes',rawp);emit('colorPlanes',cp);emit('permDigitPlanes',pd)
out.append('theorem planesOK : cyclicBigPlaneOKOfRaw full rawBigPlanes permDigitPlanes colorPlanes = true := by\n  decide +kernel\n\n#print axioms planesOK\nend CycRawPlaneW\n')
ss=''.join(out);open(outpath,'w').write(ss);print('bytes',len(ss),'W',W)
