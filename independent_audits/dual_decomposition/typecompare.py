exec(open('/tmp/compare_k9_sms_dual.py').read().split('wkeys,')[0])
# reuse funcs; compare each type by B/size signature separately using encoded canonical witness grouped only B insufficient for B1; infer primal rows directly
import collections
rows=collections.defaultdict(list)
for ln,line in enumerate(open('/tmp/leafsample/K9t_leafless/bigline_config_witness.txt')):
 ms=[int(x,16) for x in line.split(' : ')[0].split()]
 adj,branches=compress_primal(ms,9)
 sig=tuple(sorted(x.bit_count() for x in branches))
 rows[sig].append(encode_combined(9,adj,branches))
print('witness signatures', {k:len(v) for k,v in rows.items()})
for sig,lines in rows.items():
 K=9;cc=canon(lines,K,len(sig));print('wit sig',sig,'classes',len(cc))
 # generated this signature as ordered arbitrary but set compare sizes; use descending as before
 sizes=sorted(sig,reverse=True)
 gl=[]
 for adj in gen_graphs(K):
  for brs in branch_completions(K,adj[:],sizes):gl.append(encode_combined(K,adj,brs))
 gc=canon(gl,K,len(sizes));print(' gen',len(gc),'missing',len(set(gc)-set(cc)),'extra',len(set(cc)-set(gc)))
