import re,sys

def parse(s):
 lines=s.splitlines(True)
 starts=[]
 top=re.compile(r'^(?:(?:noncomputable)\s+)?(def|theorem|lemma)\s+([A-Za-z_][\w.]*)')
 keywords=re.compile(r'^(?:noncomputable\b|def\b|theorem\b|lemma\b|structure\b|namespace\b|end\b|open\b|import\b|set_option\b)')
 i=0;items=[];skel=[]
 while i<len(lines):
  # collect immediately preceding set_option lines
  optstart=i
  while i<len(lines) and lines[i].startswith('set_option '):i+=1
  m=top.match(lines[i]) if i<len(lines) else None
  if m:
   st=optstart;name=m.group(2);j=i+1
   while j<len(lines) and not keywords.match(lines[j]):j+=1
   items.append({'name':name,'start':st,'end':j,'lines':lines[st:j]})
   i=j
  else:
   # skeleton line(s); preserve by marking unique None entries
   items.append({'name':None,'start':i,'end':i+1,'lines':lines[i:i+1]})
   i+=1
 return items

def dce(inp,outp,roots):
 s=open(inp).read();items=parse(s);ds=[(i,x) for i,x in enumerate(items) if x['name']]
 idx={x['name']:i for i,x in ds}
 adj={i:set() for i,x in ds}
 for i,x in ds:
  text=''.join(x['lines'])
  for j,y in ds:
   if i==j:continue
   if re.search(r'(?<![A-Za-z0-9_])'+re.escape(y['name'])+r'(?![A-Za-z0-9_])',text):adj[i].add(j)
 reach=set()
 def dfs(i):
  if i in reach:return
  reach.add(i)
  for j in adj[i]:dfs(j)
 missing=[]
 for r in roots:
  if r in idx:dfs(idx[r])
  else:missing.append(r)
 out=[]
 for i,x in enumerate(items):
  if x['name'] is None or i in reach:out.extend(x['lines'])
 open(outp,'w').write(''.join(out))
 dead=[(i,x) for i,x in ds if i not in reach]
 print('decls',len(ds),'live',len(reach),'dead',len(dead),'deadbytes',sum(len(''.join(x['lines']).encode()) for i,x in dead),'missing',missing)
 print('topdead',sorted([(len(''.join(x['lines']).encode()),x['name']) for i,x in dead],reverse=True)[:15])
if __name__=='__main__':dce(sys.argv[1],sys.argv[2],sys.argv[3:])
