import os,re
root='/tmp/combinedsrc'
# map module names to paths for root and E19m subdir
paths={}
for dp,ds,fs in os.walk(root):
 for f in fs:
  if f.endswith('.lean'):
   rel=os.path.relpath(os.path.join(dp,f),root)[:-5].replace('/','.')
   paths[rel]=os.path.join(dp,f)
imports={}
for mod,p in paths.items():
 txt=open(p,errors='ignore').read()
 imports[mod]=[]
 for line in txt.splitlines():
  m=re.match(r'\s*import\s+([^\s]+)',line)
  if m and m.group(1) in paths:
   imports[mod].append(m.group(1))
seen=[];vis=set()
def dfs(x):
 if x in vis:return
 vis.add(x)
 for y in imports.get(x,[]):dfs(y)
 seen.append(x)
import sys
dfs(sys.argv[1] if len(sys.argv)>1 else 'B31PlaneAssembly')
print('modules',len(seen),seen)

def strip_comments(s):
 out=[];i=0;n=len(s);depth=0
 while i<n:
  if depth==0 and s.startswith('--',i):
   j=s.find('\n',i)
   if j<0:break
   out.append('\n');i=j+1
  elif depth==0 and s.startswith('/-',i):
   depth=1;i+=2
  elif depth>0:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   else:
    if s[i]=='\n':out.append('\n')
    i+=1
  else:
   out.append(s[i]);i+=1
 return ''.join(out)

chunks=[]
for mod in seen:
 s=open(paths[mod],errors='ignore').read()
 lines=[]
 for line in s.splitlines():
  if re.match(r'\s*import\s+',line):continue
  if re.match(r'\s*#print\b',line):continue
  if re.match(r'\s*#eval\b',line):continue
  if re.match(r'\s*#check\b',line):continue
  if re.match(r'\s*set_option\b',line):continue
  lines.append(line)
 s='\n'.join(lines)
 s=strip_comments(s)
 # Lean permits EOF inside an open namespace; module concatenation does not.
 # Close namespaces opened by this source chunk so later modules start at root.
 ns=[]
 for ln in s.splitlines():
  mm=re.match(r'\s*namespace\s+([\w.]+)',ln)
  if mm: ns.append(mm.group(1))
  mm=re.match(r'\s*end(?:\s+([\w.]+))?\s*$',ln)
  if mm and ns: ns.pop()
 if ns:
  s += '\n' + '\n'.join('end '+x for x in reversed(ns)) + '\n'
 chunks.append(f'-- module {mod}\n'+s)
body='\n\n'.join(chunks)
header='import OMAReductions.R_toy_scan_bucket31_R1\nimport Mathlib\n\n'
footer=sys.stdin.read() if len(sys.argv)>2 else '''

theorem OMA.solution : OMA.R_toy_scan_bucket31_R1.H1 := by
  exact B31PlaneAssembly.b31PlaneLeafEndpoint
'''
out=header+body+footer
p=sys.argv[2] if len(sys.argv)>2 else '/home/ubuntu/repos/oma-r2h2/proofs/toy-scan-bucket31.R1.H1.lean'
open(p,'w').write(out)
print('bytes',len(out),'path',p)
