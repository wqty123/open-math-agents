# Generate a Lean kernel-checkable nested-tree representation of pbd6_scan_cert.bin.
import struct

def parse_cert(path='/tmp/r2h2handoff/pbd6_scan_cert.bin'):
    raw=open(path,'rb').read();assert raw[:4]==b'P6T1'
    n,npairs,nsub,nnodes=struct.unpack('<BBHI',raw[4:12]);p=12
    subsets=[]
    for _ in range(nsub):
        sz=raw[p];p+=1;ss=list(raw[p:p+sz]);p+=sz
        bm=struct.unpack('<H',raw[p:p+2])[0];p+=2
        subsets.append((ss,bm))
    pos=[p]
    def parse():
        q=pos[0]
        cov,depth,status,pair,nopt=struct.unpack('<IBBBB',raw[q:q+8]);pos[0]+=8
        opts=[]
        for _ in range(nopt):
            ix=struct.unpack('<H',raw[pos[0]:pos[0]+2])[0];pos[0]+=2;opts.append(ix)
        children=[(ix,parse()) for ix in opts]
        return {'cov':cov,'depth':depth,'status':status,'pair':pair,'children':children}
    root=parse();assert pos[0]==len(raw)
    return n,npairs,subsets,root

def lean_list(xs):return '['+', '.join(map(str,xs))+']'

def emit_node(x,ind='  '):
    ch=', '.join(f'({ix}, {emit_node(c,ind)})' for ix,c in x['children'])
    return f'PNode.mk {x["cov"]} {x["depth"]} {x["status"]} {x["pair"]} [{ch}]'

def emit():
    n,npairs,subsets,root=parse_cert()
    pairs=[]
    for j in range(1,n):
        pass
    from itertools import combinations
    pairs=list(combinations(range(n),2))
    out=[]
    out.append('set_option maxRecDepth 1000000\nset_option maxHeartbeats 10000000\n')
    out.append('inductive PNode where\n  | mk (cov depth status pair : Nat) (children : List (Nat × PNode))\n\ndef PNode.cov : PNode → Nat\n  | .mk c _ _ _ _ => c\ndef PNode.depth : PNode → Nat\n  | .mk _ d _ _ _ => d\ndef PNode.status : PNode → Nat\n  | .mk _ _ s _ _ => s\ndef PNode.pair : PNode → Nat\n  | .mk _ _ _ p _ => p\ndef PNode.children : PNode → List (Nat × PNode)\n  | .mk _ _ _ _ ch => ch\n')
    out.append('def memNat (xs : List Nat) (a : Nat) : Bool := xs.any fun x => x == a\n')
    out.append('def arithBit (x i : Nat) : Bool := Nat.testBit x i\n')
    out.append('def masksDisjoint (_width x y : Nat) : Bool := Nat.land x y == 0\n')
    out.append('def pairMask (pairs : List (Nat × Nat)) (ss : List Nat) : Nat :=\n  (pairs.zip (List.range pairs.length)).foldl (fun acc pi =>\n    if memNat ss pi.1.1 && memNat ss pi.1.2 then acc + 2 ^ pi.2 else acc) 0\n')
    out.append('def firstUncovered (width cov : Nat) : Nat :=\n  ((List.range width).find? fun i => !(arithBit cov i)).getD 255\n')
    out.append('def subsetList : List (List Nat) := [\n')
    out.append(',\n'.join('  '+lean_list(ss) for ss,bm in subsets))
    out.append('\n]\n')
    out.append('def pairList : List (Nat × Nat) := [\n')
    out.append(',\n'.join(f'  ({a},{b})' for a,b in pairs))
    out.append('\n]\n')
    out.append('def pbdWidth : Nat := 15\n')
    out.append('def fullMask : Nat := 2 ^ pbdWidth - 1\n')
    out.append('def calcOptions (cov pair : Nat) : List Nat :=\n  let a := (pairList.getD pair (0,0)).1\n  let b := (pairList.getD pair (0,0)).2\n  ((subsetList.zip (List.range subsetList.length)).filterMap fun si =>\n    let ss := si.1; let ix := si.2; let bm := pairMask pairList ss\n    if memNat ss a && memNat ss b && masksDisjoint pbdWidth bm cov then some ix else none)\n')
    out.append('def childKeys (xs : List (Nat × PNode)) : List Nat := xs.map Prod.fst\n')
    out.append('def validNode : Nat → PNode → Nat → Nat → Bool\n')
    out.append('  | 0, _, _, _ => false\n')
    out.append('  | fuel+1, node, cov, depth =>\n')
    out.append('      node.cov == cov && node.depth == depth &&\n')
    out.append('      if cov == fullMask then\n        node.status == 1 && node.pair == 255 && node.children.isEmpty\n')
    out.append('      else\n        let pair := firstUncovered pbdWidth cov\n        let opts := calcOptions cov pair\n        if opts.isEmpty then\n          node.status == 0 && node.pair == pair && node.children.isEmpty\n        else\n          node.status == 2 && node.pair == pair && childKeys node.children == opts &&\n          node.children.all fun ch =>\n            let ss := subsetList.getD ch.1 []\n            let bm := pairMask pairList ss\n            validNode fuel ch.2 (cov + bm) (depth + 1)\n')
    out.append('def pbd6Tree : PNode := '+emit_node(root)+'\n')
    out.append('def pbd6Valid : Bool := validNode 32 pbd6Tree 0 0\n')
    out.append('theorem pbd6_scan_valid : pbd6Valid = true := by decide\n')
    open('/tmp/r2h2handoff/PBD6ScanKernelProto.lean','w').write(''.join(out))

if __name__=='__main__':emit()
