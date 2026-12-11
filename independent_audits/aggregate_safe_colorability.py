# aggregate generalized-safe-list colorability over up to 20 loop-injective labelings per row
exec(open('/tmp/analyze_safe_lists20.py').read().split('out=[]')[0])
import json,collections
stats=collections.defaultdict(lambda:[0,0,[]])
examples={}
for line in open('/tmp/loop_labels20_each.jsonl'):
 rec=json.loads(line)
 if rec['code']<0:continue
 a=analyze(rec['row'],rec['label'])
 st=stats[rec['row']];st[1]+=1;st[0]+=a['colorable'];st[2].append(([len(z) for z in a['lists']],a['colorable'],rec['code']))
 if a['colorable'] and rec['row'] not in examples:examples[rec['row']]=(rec,a)
print('row summary: colorable/total')
for r in sorted(stats):print(r,stats[r][0],'/',stats[r][1],stats[r][2][:3])
print('rows with any',sum(1 for r in stats if stats[r][0]>0),'of',len(stats))
print('example rows',sorted(examples))
# save first successful example per row
out=[]
for r,(rec,a) in examples.items():out.append(dict(row=r,code=rec['code'],label=rec['label'],lists=a['lists'],chosen=a['chosen'],inc=a['inc']))
json.dump(out,open('/tmp/safe_success_examples.json','w'),indent=2)
