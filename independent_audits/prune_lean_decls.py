import re,sys
inp=sys.argv[1];outp=sys.argv[2];usedfile=sys.argv[3]
text=open(inp).read()
used=set(open(usedfile).read().split())
# Split generated file into header/body/footer.
marker='\ntheorem OMA.solution'
pos=text.index(marker)
headbody=text[:pos]
footer=text[pos:]
header='import OMAReductions.R_toy_scan_bucket31_R1\nimport Mathlib\n\n'
assert headbody.startswith(header)
body=headbody[len(header):]
lines=body.splitlines()
# top-level declarations in these sources begin in column zero.
start_re=re.compile(r'^(noncomputable\s+def|def|theorem|lemma|abbrev|instance|inductive|structure)\s+([^\s:(\[{]+)')
control_re=re.compile(r'^(namespace\s+[\w.]+|end(?:\s+[\w.]+)?\s*|open\b.*|variable\b.*)\s*$')
starts=[]
for i,l in enumerate(lines):
 if start_re.match(l): starts.append(i)
# end of a declaration: next declaration or any col0 control command.
decls=[]
for idx,i in enumerate(starts):
 j=len(lines)
 for k in range(i+1,len(lines)):
  if start_re.match(lines[k]) or control_re.match(lines[k]):
   j=k;break
 m=start_re.match(lines[i])
 kind,name=m.group(1),m.group(2)
 decls.append({'start':i,'end':j,'kind':kind,'name':name})
# assign namespace by scanning up to declaration start
for d in decls:
 ns=[]
 for l in lines[:d['start']]:
  m=re.match(r'^namespace\s+([\w.]+)',l)
  if m:
   ns.extend(m.group(1).split('.'))
   continue
  m=re.match(r'^end(?:\s+([\w.]+))?\s*$',l)
  if m and ns:
   # all these sources use one-component namespaces; explicit end closes the innermost one
   ns.pop()
 d['full']='.'.join(ns+[d['name']]) if ns else d['name']
 d['ns']='.'.join(ns)
 d['text']='\n'.join(lines[d['start']:d['end']])
# seed declarations whose constant or any generated auxiliary constant occurs in logical closure
keep=set()
for i,d in enumerate(decls):
 n=d['full']
 if n in used or any(c.startswith(n+'.') for c in used):
  keep.add(i)
# syntactic overclosure: preserve identifiers textually referenced by kept declarations,
# including simp arguments that proof irrelevance can erase from the final proof term.
byfull={d['full']:i for i,d in enumerate(decls)}
bysimple={}
for i,d in enumerate(decls):
 bysimple.setdefault(d['name'],[]).append(i)
# also allow namespace-suffix resolution (`Foo.bar` when full is `A.Foo.bar`)
bysuffix={}
for i,d in enumerate(decls):
 parts=d['full'].split('.')
 for k in range(len(parts)):
  bysuffix.setdefault('.'.join(parts[k:]),[]).append(i)
ident_re=re.compile(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z0-9_]+)*')
changed=True
while changed:
 changed=False
 add=set()
 for i in list(keep):
  for tok in ident_re.findall(decls[i]['text']):
   targets=[]
   if tok in byfull:targets.append(byfull[tok])
   targets+=bysimple.get(tok,[])
   targets+=bysuffix.get(tok,[])
   for j in targets:
    if j not in keep:add.add(j)
 if add:
  keep|=add;changed=True
# Compute namespaces with retained declarations.
retained_ns=set()
for i in keep:
 ns=decls[i]['ns']
 if ns:retained_ns.add(ns)
# render: retain control lines plus kept declarations; comments already stripped by generator.
keptlines=[]
i=0
decl_at={d['start']:di for di,d in enumerate(decls)}
while i<len(lines):
 if i in decl_at:
  di=decl_at[i];d=decls[di]
  if di in keep:
   keptlines.extend(lines[d['start']:d['end']])
  i=d['end'];continue
 l=lines[i]
 if re.match(r'^(namespace\b|end\b|variable\b)',l):
  keptlines.append(l)
 elif re.match(r'^open\b',l):
  parts=l.split()
  kept=[parts[0]]
  for tok in parts[1:]:
   # drop references to source namespaces from which nothing survives; keep Mathlib/general namespaces
   if tok in retained_ns or tok not in {d['ns'].split('.')[-1] for d in decls if d['ns']}:
    kept.append(tok)
  if len(kept)>1:keptlines.append(' '.join(kept))
 elif l.strip()=='' :
  # keep at most one blank line; output compaction happens later anyway
  if keptlines and keptlines[-1]!='':keptlines.append('')
 i+=1
pruned=header+'\n'.join(keptlines)+footer
open(outp,'w').write(pruned)
print('decls',len(decls),'seeded/kept',len(keep),'bytes',len(pruned.encode()))
for di,d in enumerate(decls):
 if di in keep: print('KEEP',d['full'])
