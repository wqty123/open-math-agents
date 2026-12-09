import json,glob,re
from pathlib import Path
repo=Path('/home/ubuntu/repos/oma-r2h2')
# Latest checker result for each artifact file.
checks={}
for fn in glob.glob('/tmp/check*.json'):
    try:
        d=json.load(open(fn))
    except Exception:
        continue
    f=d.get('file')
    if not f or not str(f).startswith(('proofs/Erdos19.erdos_19.R2.H2.R1','reductions/Erdos19.erdos_19.R2.H2.R1')):
        continue
    mt=Path(fn).stat().st_mtime
    if f not in checks or mt>=checks[f][0]:
        audit=None
        m=re.search(r'OMA_AUDIT_[0-9a-f]+',d.get('log',''))
        if m: audit=m.group(0)
        checks[f]=(mt,d.get('verdict'),audit,fn)

# Accepted before the current validation batch; retained from the session audit log.
manual_accepted={
 'proofs/Erdos19.erdos_19.R2.H2.R1.H1.R1.H2.lean':'OMA_AUDIT_cb831e6425974816a99fe36941e617f0',
 'proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H2.lean':'OMA_AUDIT_9878f15be027a4b1cf336d8449d3e272',
 'proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H2.lean':'OMA_AUDIT_ebc7982c896fe9a61bab44b12a2abb48',
 'proofs/Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.lean':'OMA_AUDIT_b9aec52db32a215fb1848e1ee96cd32e',
 'proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.lean':'OMA_AUDIT_e0c8218df1417cdfb4e3ecbf3a1dc0e3',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H1.R1.lean':'OMA_AUDIT_98a2210d20fc59edf045cd5dfc786c81',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H1.R1.H3.R1.lean':'OMA_AUDIT_7a8f241ced1430b6202134e6da1d20b2',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.lean':'OMA_AUDIT_222fb0253c941001592755fe2dce0c75',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.lean':'OMA_AUDIT_f1be26a7b8b887a2fb0121db556b74a0',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.lean':'OMA_AUDIT_ed26c3147f6e52a647cf756ed1f5cbd0',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.lean':'OMA_AUDIT_0b3a0ab39156d12ace5b0c3ee9157ea5',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.lean':'OMA_AUDIT_7b960fa66378e878361b0519ef47734f',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean':'OMA_AUDIT_4c15b8e93557331c2b667309f22539fb',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R2.lean':'OMA_AUDIT_ac2547c301403fb9124c9438d8a67747',
 'reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.lean':'OMA_AUDIT_92be8c98e9818a667861c6db35c899f4',
}
manual_peak_rss={
 'proofs/Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean':9177604*1024,
 'proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean':8985760*1024,
}
proofs=sorted(str(p.relative_to(repo)) for p in repo.glob('proofs/Erdos19.erdos_19.R2.H2.R1*.lean'))
reductions=sorted(str(p.relative_to(repo)) for p in repo.glob('reductions/Erdos19.erdos_19.R2.H2.R1*.lean'))
allfiles=proofs+reductions
accepted={}
for f in allfiles:
    if f in checks and checks[f][1]=='accepted':
        rec={'audit':checks[f][2]}
        outfn=checks[f][3].removesuffix('.json')+'.out'
        try:
            out=open(outfn).read()
            mt=re.search(r'lean=([0-9.]+).*total=([0-9.]+)',out)
            if mt:
                rec['lean_seconds']=float(mt.group(1))
                rec['total_check_seconds']=float(mt.group(2))
        except Exception:
            pass
        accepted[f]=rec
for f,a in manual_accepted.items():
    accepted.setdefault(f,{'audit':a,'basis':'accepted earlier in this session'})
parent='reductions/Erdos19.erdos_19.R2.H2.R1.lean'
pending_checker=[f for f in allfiles if f not in accepted and f!=parent]
# Minimal closure tree computed from direct-proof/reduction alternatives.
minimal={'artifacts':[],'missing':[]}
mf=repo/'r2h2_minimal.json'
if mf.exists():
    minimal=json.loads(mf.read_text())
# Explicitly useful frontier descriptions; exact open leaves depend on which prerequisite reductions are merged.
status={
 'branch':'devin/r2h2-artifacts-20261209',
 'generated_utc':__import__('datetime').datetime.utcnow().replace(microsecond=0).isoformat()+'Z',
 'parent_pr':238721,
 'submitted_parent_file':'reductions/Erdos19.erdos_19.R2.H2.R1.lean',
 'notes':[
  'proofs/...R1.H2 files are direct kernel proofs closing near-block branches in both sparse and dense pair-core lines',
  'all files pass tools/lint.py; checker_accepted entries were validated by official tools/check.sh',
  'lint_only entries are mechanical ports awaiting official checker validation; do not submit them as proofs until individually accepted',
  'submission order must wait for prerequisite parent reductions to merge',
  'batch packaging: [batch] may combine a proof with its direct reduction, but not chained multi-level reductions; files with unknown/high memory risk should be single-file PRs until peak RSS is measured below the 6G batch cap'
 ],
 'counts':{'proofs':len(proofs),'reductions':len(reductions),'checker_accepted':len(accepted),'lint_only_or_failed':len(pending_checker),'submitted_parent_excluded':1},
 'checker_accepted':accepted,
 'lint_only_or_failed':pending_checker,
 'minimal_closure_tree':{'artifact_count':len(minimal['artifacts']),'open_frontier_leaf_count':len(minimal['missing']),'artifacts':minimal['artifacts'],'open_frontier_leaves':minimal['missing']},
 'submission_order':[
  {'file':f,'kind':f.split('/')[0][:-1],'depth':f.split('/')[-1].removesuffix('.lean').count('.'),
   'checker_accepted':f in accepted,
   'size_bytes':(repo/f).stat().st_size,
   'batch_memory_risk':('measured_over_6g' if f in manual_peak_rss and manual_peak_rss[f]>6*1024**3 else 'high_file_over_400k' if (repo/f).stat().st_size>400*1024 else 'unknown_needs_peak_rss'),
   'peak_rss_bytes':manual_peak_rss.get(f)}
  for f in sorted((x for x in allfiles if x!='reductions/Erdos19.erdos_19.R2.H2.R1.lean'),
                  key=lambda x:(x.split('/')[-1].removesuffix('.lean').count('.'),x))
 ],
}
(repo/'r2h2_status.json').write_text(json.dumps(status,indent=2,sort_keys=True)+'\n')
print(json.dumps(status['counts']))
print('accepted sample',len(accepted),'pending',len(pending_checker))
