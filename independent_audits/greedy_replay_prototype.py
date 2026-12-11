"""Reference implementation of the D13G0001 greedy replay prototype."""
import itertools,random

P=13

def verts(m):
    return [x for x in range(P) if (m>>x)&1]

def remap(m,perm):
    out=0
    for x in range(P):
        if (m>>x)&1:
            out|=1<<perm[x]
    return out

def default_perms(n=32,seed=1):
    rng=random.Random(seed)
    out=[]
    for _ in range(n):
        q=list(range(P));rng.shuffle(q);out.append(q)
    return out

def ordered_blocks(big_masks,perm):
    big=sorted(remap(m,perm) for m in big_masks)
    usedpairs=set()
    for m in big:
        for a,b in itertools.combinations(verts(m),2):
            usedpairs.add((1<<a)|(1<<b))
    pairs=sorted((1<<a)|(1<<b) for a,b in itertools.combinations(range(P),2)
                 if ((1<<a)|(1<<b)) not in usedpairs)
    return big+pairs

def greedy_replay(big_masks,perm):
    """Return the first-fit color list in block order, or None if color 13 is needed."""
    color_at_vertex=[0]*P
    colors=[]
    for m in ordered_blocks(big_masks,perm):
        forbidden=0
        vv=verts(m)
        for x in vv:
            forbidden|=color_at_vertex[x]
        c=0
        while c<13 and ((forbidden>>c)&1):
            c+=1
        if c>=13:
            return None
        bit=1<<c
        for x in vv:
            color_at_vertex[x]|=bit
        colors.append(c)
    return colors

def validate_coloring(big_masks,perm,colors):
    blocks=ordered_blocks(big_masks,perm)
    if colors is None or len(colors)!=len(blocks) or any(not 0<=c<13 for c in colors):
        return False
    for i,a in enumerate(blocks):
        for j in range(i):
            if (a&blocks[j]) and colors[i]==colors[j]:
                return False
    return True

if __name__=='__main__':
    import json
    print(json.dumps(default_perms()))
