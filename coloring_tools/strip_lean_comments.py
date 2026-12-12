import sys

def strip(s):
 out=[];i=0;n=len(s);depth=0
 while i<n:
  if depth==0 and s.startswith('--',i):
   j=s.find('\n',i)
   if j<0:break
   out.append('\n');i=j+1
  elif s.startswith('/-',i):
   depth+=1;i+=2
  elif depth and s.startswith('-/',i):
   depth-=1;i+=2
  else:
   if depth==0:out.append(s[i])
   i+=1
 return ''.join(out)
for inp,outp in zip(sys.argv[1::2],sys.argv[2::2]):
 s=open(inp).read();s=strip(s)
 # collapse 3+ newlines
 while '\n\n\n' in s:s=s.replace('\n\n\n','\n\n')
 open(outp,'w').write(s)
 print(inp,len(s.encode()))
