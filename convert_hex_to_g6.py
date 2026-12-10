import sys

def encode_g6(a):
    n=len(a);bits=[]
    for j in range(1,n):
        for i in range(j):bits.append((a[i]>>j)&1)
    while len(bits)%6:bits.append(0)
    s=chr(63+n)
    for i in range(0,len(bits),6):
        v=0
        for b in bits[i:i+6]:v=(v<<1)|b
        s+=chr(63+v)
    return s

inp,out=sys.argv[1],sys.argv[2]
with open(out,'w') as f:
    for line in open(inp):
        a=[int(x,16) for x in line.split()]
        f.write(encode_g6(a)+'\n')
