import networkx as nx
from collections import defaultdict

def decg6(line):
    s=line.strip();n=ord(s[0])-63;bits=[]
    for ch in s[1:]:
        v=ord(ch)-63
        bits.extend((v>>k)&1 for k in range(5,-1,-1))
    g=nx.Graph();g.add_nodes_from(range(n));p=0
    for j in range(1,n):
        for i in range(j):
            if bits[p]:g.add_edge(i,j)
            p+=1
    return g

def inv(g):
    deg=sorted(dict(g.degree()).values())
    tri=sum(len(set(g[u])&set(g[v])) for u,v in g.edges())//3
    return (g.number_of_edges(),tri,tuple(deg))

def compare(path_a,path_b):
    A=[decg6(x) for x in open(path_a)]
    B=[decg6(x) for x in open(path_b)]
    buckets=defaultdict(list)
    for i,g in enumerate(A):buckets[inv(g)].append(i)
    matched=set();missing=[]
    for j,g in enumerate(B):
        hit=None
        for i in buckets.get(inv(g),[]):
            if nx.is_isomorphic(g,A[i]):hit=i;break
        if hit is None:missing.append(j)
        else:matched.add(hit)
    return {'rows_a':len(A),'rows_b':len(B),'b_hits':len(B)-len(missing),'a_matched':len(matched),'missing':len(missing)}

if __name__=='__main__':
    print(compare('/tmp/r2h2handoff/exactcrit_n9_r5.graph6','/tmp/r2h2handoff/g9_exact5_generated.graph6'))
