import sys,random,itertools,collections,time
sys.path.insert(0,'/tmp')
from test_k11_random_linear import gen,pairs_outside
from test_bkw_two_stage import testrow
rng=random.Random(22);ct=collections.Counter();t=time.time()
for z in range(100):
 ts=gen(rng);blocks=[sum(1<<v for v in x) for x in ts];pairs=pairs_outside(ts)
 r=testrow(blocks,pairs);ct[r]+=1
print(ct,'time',time.time()-t)
