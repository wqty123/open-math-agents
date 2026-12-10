import json
def pack(width,xs):
 out=0
 for i,x in enumerate(xs):out+=x<<(width*i)
 return out
inp='/home/ubuntu/highclique9319_rowcertificates.jsonl';outp='/home/ubuntu/highclique9319_packedperm_rowcerts.txt'
cnt=0
with open(outp,'w') as f:
 for line in open(inp):
  c=json.loads(line);perm=[None]*13
  for k,v in enumerate(c['order']):perm[v]=k
  miss=next(v for v in range(13) if perm[v] is None);perm[miss]=12
  w=pack(5,perm);pc=pack(4,c['colors']);cnt+=1
  f.write(str(w)+' | '+' '.join(map(str,c['targetBlocks']))+' | '+' '.join(map(str,c['certBlocks']))+' | '+str(pc)+'\n')
print('rows',cnt)
