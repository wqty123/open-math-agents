import re,sys
inp=sys.argv[1];outp=sys.argv[2];usedfile=sys.argv[3]
text=open(inp).read()
used=set(open(usedfile).read().split())
# strip line comments and block comments/doc comments while preserving line count approximately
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
text=strip_comments(text)
lines=text.splitlines()
# remove print/eval/check lines (they are not production declarations)
lines=[l for l in lines if not re.match(r'^\s*#(print|eval|check)\b',l)]
start_re=re.compile(r'^(noncomputable\s+def|def|theorem|lemma|abbrev|instance|inductive|structure)\s+([^\s:(\[{]+)')
control_re=re.compile(r'^(namespace\s+[\w.]+|end(?:\s+[\w.]+)?\s*|open\b.*|variable\b.*|import\b.*|set_option\b.*)\s*$')
starts=[i for i,l in enumerate(lines) if start_re.match(l)]
decls=[]
for i in starts:
 j=len(lines)
 for k in range(i+1,len(lines)):
  if start_re.match(lines[k]) or control_re.match(lines[k]):
   j=k;break
 m=start_re.match(lines[i])
 decls.append({'start':i,'end':j,'kind':m.group(1),'name':m.group(2)})
for d in decls:
 ns=[]
 for l in lines[:d['start']]:
  m=re.match(r'^namespace\s+([\w.]+)',l)
  if m: ns.extend(m.group(1).split('.'))
  m=re.match(r'^end(?:\s+([\w.]+))?\s*$',l)
  if m and ns: ns.pop()
 d['full']='.'.join(ns+[d['name']]) if ns else d['name']
 d['ns']='.'.join(ns)
 d['text']='\n'.join(lines[d['start']:d['end']])
keep=set()
for i,d in enumerate(decls):
 n=d['full']
 if n in used or any(c.startswith(n+'.') for c in used): keep.add(i)
byfull={d['full']:i for i,d in enumerate(decls)}
bysimple={}
for i,d in enumerate(decls): bysimple.setdefault(d['name'],[]).append(i)
bysuffix={}
for i,d in enumerate(decls):
 parts=d['full'].split('.')
 for k in range(len(parts)): bysuffix.setdefault('.'.join(parts[k:]),[]).append(i)
ident_re=re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z0-9_]+)*')
changed=True
while changed:
 changed=False;add=set()
 for i in list(keep):
  for tok in ident_re.findall(decls[i]['text']):
   targets=[]
   if tok in byfull:targets.append(byfull[tok])
   targets+=bysimple.get(tok,[]);targets+=bysuffix.get(tok,[])
   for j in targets:
    if j not in keep:add.add(j)
 if add: keep|=add;changed=True
retained_ns={decls[i]['ns'] for i in keep if decls[i]['ns']}
source_nss={d['ns'].split('.')[-1] for d in decls if d['ns']}
keptlines=[];i=0;decl_at={d['start']:di for di,d in enumerate(decls)}
while i<len(lines):
 if i in decl_at:
  di=decl_at[i];d=decls[di]
  if di in keep:keptlines.extend(lines[d['start']:d['end']])
  i=d['end'];continue
 l=lines[i]
 if re.match(r'^(import\b|namespace\b|end\b|variable\b|set_option\b)',l):keptlines.append(l)
 elif re.match(r'^open\b',l):
  parts=l.split();kept=[parts[0]]
  for tok in parts[1:]:
   if tok in retained_ns or tok not in source_nss:kept.append(tok)
  if len(kept)>1:keptlines.append(' '.join(kept))
 elif l.strip()=='' and keptlines and keptlines[-1]!='':keptlines.append('')
 i+=1
pruned='\n'.join(keptlines)+'\n'
open(outp,'w').write(pruned)
print('decls',len(decls),'kept',len(keep),'bytes',len(pruned.encode()))
from collections import Counter
print('roots',Counter(decls[i]['full'].split('.')[0] for i in keep).most_common(30))
