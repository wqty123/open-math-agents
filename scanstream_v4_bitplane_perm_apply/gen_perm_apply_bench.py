import random,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1024
random.seed(5)
# lane-varying permutations p: output vertex v selects input vertex invp[v]
perms=[];invps=[]
for q in range(N):
 p=list(range(13));random.shuffle(p);perms.append(p)
 inv=[0]*13
 for outv,inu in enumerate(p):inv[outv]=inu
 invps.append(inv)
# random input incidence rows 11x13, density .3
inp=[[[1 if random.random()<.3 else 0 for _ in range(N)] for v in range(13)] for j in range(11)]
out=[[[0 for _ in range(N)] for v in range(13)] for j in range(11)]
for q in range(N):
 inv=invps[q]
 for j in range(11):
  for v in range(13):out[j][v][q]=inp[j][inv[v]][q]
def plane(bits):
 x=0
 for i,b in enumerate(bits):x|=b<<i
 return x
# planes
pp=[[plane([1 if invps[q][v]==u else 0 for q in range(N)]) for u in range(13)] for v in range(13)]
ip=[[plane(inp[j][v]) for v in range(13)] for j in range(11)]
op=[[plane(out[j][v]) for v in range(13)] for j in range(11)]
o=[]
o.append('import E19m.TerminalCompute\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 4000000\nnamespace PermApplyBench\n')
for v in range(13):
 for u in range(13):o.append(f'def p{v}_{u} : Nat := '+hex(pp[v][u]))
for j in range(11):
 for v in range(13):o.append(f'def i{j}_{v} : Nat := '+hex(ip[j][v]))
# output rows
for j in range(11):
 for v in range(13):
  terms=[f'(p{v}_{u} &&& i{j}_{u})' for u in range(13)]
  o.append(f'def o{j}_{v} : Nat := '+ ' ||| '.join(terms))
# expected
for j in range(11):
 for v in range(13):o.append(f'def x{j}_{v} : Nat := '+hex(op[j][v]))
checks=[f'o{j}_{v} = x{j}_{v}' for j in range(11) for v in range(13)]
# need boolean equality == for Bool; theorem can be conjunction? use Bool chain
o.append('def ok : Bool := '+ ' && '.join(c.replace(' = ',' == ') for c in checks))
o.append('theorem perm_ok : ok = true := by\n  decide +kernel')
o.append('end PermApplyBench')
path=f'/tmp/combinedsrc/PermApplyBench{N}.lean'
open(path,'w').write('\n'.join(o)+'\n')
print(path,len('\n'.join(o)))
