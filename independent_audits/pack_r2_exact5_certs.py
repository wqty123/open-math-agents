def pack(width,xs):
 out=0
 for i,x in enumerate(xs):out+=x<<(width*i)
 return out
inp='/home/ubuntu/r2_exact5_certificates.txt';outp='/home/ubuntu/r2_exact5_certificates_packed.txt'
maxpl=maxpp=0;cnt=0
with open(outp,'w') as f:
 for line in open(inp):
  a,b,c=line.strip().split('|');parts=a.split();ms=list(map(int,parts[1:]));lc=list(map(int,b.split()));pc=list(map(int,c.split()))
  pl=pack(3,lc);pp=pack(4,pc);maxpl=max(maxpl,pl.bit_length());maxpp=max(maxpp,pp.bit_length());cnt+=1
  f.write(' '.join(map(str,ms))+' | '+str(pl)+' '+str(pp)+'\n')
print('rows',cnt,'maxLargeBits',maxpl,'maxPairBits',maxpp)
