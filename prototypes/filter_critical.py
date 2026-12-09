def parse(line):
    return [list(map(int, part.split(','))) for part in line.strip().split(';') if part.strip()]

def full_edges(blocks,n=13):
    edges=[tuple(sorted(b)) for b in blocks]
    covered=set()
    for b in blocks:
        for i,x in enumerate(b):
            for y in b[i+1:]: covered.add(tuple(sorted((x,y))))
    pairs=[]
    for i in range(n):
        for j in range(i+1,n):
            if (i,j) not in covered:pairs.append((i,j))
    return edges+pairs,len(blocks)
