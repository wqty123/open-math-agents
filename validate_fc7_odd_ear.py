import networkx as nx
from itertools import combinations
from functools import lru_cache

def dedup_add(lst,g):
    for h in lst:
        if nx.is_isomorphic(g,h):return False
    lst.append(g.copy());return True

def gen_fc(n,maxdeg):
    layers={}
    for c in range(3,n+1,2):
        if c in (3,5,7,9) and c<=n:
            g=nx.cycle_graph(c);layers.setdefault(c,[]);dedup_add(layers[c],g)
    for size in range(3,n):
        if size not in layers:continue
        for g in list(layers[size]):
            dg=dict(g.degree())
            # open odd ears length3+, endpoints distinct
            for a,b in combinations(range(size),2):
                if dg[a]>=maxdeg or dg[b]>=maxdeg:continue
                for L in range(3,n-size+2,2):
                    av=L-1
                    if size+av>n:continue
                    q=g.copy();q.add_nodes_from(range(size,size+av));prev=a
                    for x in range(size,size+av):q.add_edge(prev,x);prev=x
                    q.add_edge(prev,b)
                    if max(dict(q.degree()).values())<=maxdeg:dedup_add(layers.setdefault(size+av,[]),q)
            # closed odd ears length3+
            for a in range(size):
                if dg[a]>maxdeg-2:continue
                for L in range(3,n-size+2,2):
                    av=L-1
                    if size+av>n:continue
                    q=g.copy();q.add_nodes_from(range(size,size+av));prev=a
                    for x in range(size,size+av):q.add_edge(prev,x);prev=x
                    q.add_edge(prev,a)
                    if max(dict(q.degree()).values())<=maxdeg:dedup_add(layers.setdefault(size+av,[]),q)
    # chord closure at target order
    finals=[]
    def close(g):
        if not dedup_add(finals,g):return
        # adding all subsets by recursion, not just one-step closure would miss sequences? one-step closure recursive from every new graph is complete
        for u,v in combinations(range(n),2):
            if not g.has_edge(u,v) and g.degree(u)<maxdeg and g.degree(v)<maxdeg:
                q=g.copy();q.add_edge(u,v);close(q)
    for sk in layers.get(n,[]):close(sk)
    return layers,finals

def coverable(g,k):
    n=g.number_of_nodes();full=(1<<n)-1
    am={u:sum(1<<v for v in g[u]) for u in g}
    cl=[]
    for mask in range(1,1<<n):
        vs=[i for i in range(n) if mask>>i&1]
        if all((am[x]>>y)&1 for ii,x in enumerate(vs) for y in vs[ii+1:]):cl.append(mask)
    @lru_cache(None)
    def rec(rem,p):
        if not rem:return p==0
        if p==0:return False
        x=(rem&-rem).bit_length()-1
        return any((c>>x)&1 and not c&~rem and rec(rem&~c,p-1) for c in cl)
    return rec(full,k)

def decg6(line):
    s=line.strip();n=ord(s[0])-63;bits=[]
    for ch in s[1:]:
        v=ord(ch)-63;bits += [(v>>k)&1 for k in range(5,-1,-1)]
    g=nx.Graph();g.add_nodes_from(range(n));p=0
    for j in range(1,n):
        for i in range(j):
            if bits[p]:g.add_edge(i,j)
            p+=1
    return g
layers,fc=gen_fc(7,3)
ex=[g for g in fc if not coverable(g,3)]
cat=[decg6(x) for x in open('/tmp/r2h2handoff/exactcrit_n7_r4.graph6')]
miss=[]
for g in ex:
    if not any(nx.is_isomorphic(g,h) for h in cat):miss.append(g)
back=set()
for h in cat:
    for i,g in enumerate(ex):
        if nx.is_isomorphic(g,h):back.add(i);break
print('skeletons',{k:len(v) for k,v in layers.items()},'fc',len(fc),'exact4',len(ex),'catalog',len(cat),'hits',len(ex)-len(miss),'back',len(back),'missing',len(miss))
print('exact tridist',sorted((sum(len(set(g[u])&set(g[v])) for u,v in g.edges())//3 for g in ex)))
