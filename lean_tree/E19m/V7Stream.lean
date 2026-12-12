import E19m.CandMask
import E19m.BS
import E19m.Mem
import E19m.PackedStatic

open E19BS E19Sat E19AtomicMask E19Atomic E19SatQ E19GroupBits E19Direct E19E2E E19CandMask E19Mem E19PackedStatic

namespace E19V7Stream

inductive NTree where
  | leaf : NTree
  | node : ℕ → ℕ → NTree → NTree → NTree

def nlookup : NTree → ℕ → Option ℕ
  | .leaf, _ => none
  | .node k v l r, x =>
    if x = k then some v else if x < k then nlookup l x else nlookup r x

def buildTreeAux : ℕ → List (ℕ × ℕ) → NTree
  | 0, _ => .leaf
  | _, [] => .leaf
  | fuel+1, xs =>
    let n := xs.length / 2
    let mid := xs.getD n (0,0)
    .node mid.1 mid.2 (buildTreeAux fuel (xs.take n)) (buildTreeAux fuel (xs.drop (n+1)))

def buildTree (xs : List (ℕ × ℕ)) : NTree := buildTreeAux (xs.length+1) xs

def invTree (candL : List ℕ) : NTree := buildTree candL.zipIdx

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

def sortNats : List ℕ → List ℕ
  | [] => []
  | x :: xs => insNat x (sortNats xs)

def mapIdx (it : NTree) (candL : List ℕ) (packed x : ℕ) : ℕ :=
  let im := applyMaskPos 13 packed (candL.getD x 0)
  (nlookup it im).getD 0

def witnessTarget (it : NTree) (candL : List ℕ) (packed : ℕ) (child : List ℕ) : List ℕ :=
  sortNats (child.map (mapIdx it candL packed))

def keyOf (sup b : ℕ) : ℕ := ((b &&& sup) <<< 3) + popc (outMask sup b)

/-- Compress a support intersection by deleting non-support bit positions.  For a fixed
support this is injective; processing order/reversal is irrelevant because it is consistent. -/
def compressSupAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n+1, sup, x, acc =>
    let bit := if (sup &&& 1) != 0 then x &&& 1 else 0
    compressSupAux n (sup >>> 1) (x >>> 1) ((acc <<< 1) ||| bit)

def compressSup (sup x : ℕ) : ℕ := compressSupAux 13 sup x 0

def keyOfC (sup b : ℕ) : ℕ := (compressSup sup (b &&& sup) <<< 3) + popc (outMask sup b)

/-- Accumulate directness for unused-vertex classes in one pass over the legal-candidate bitset. -/
def appendOnly : List ℕ → ℕ → Bool
  | [], _ => true
  | [x], a => x < a
  | _ :: xs, a => appendOnly xs a

def classTable (candL : List ℕ) (sup : ℕ) (mem : List ℕ → Bool) (t children : List ℕ) :
    List ℕ → List (ℕ × ℕ × Bool) → List (ℕ × ℕ × Bool)
  | [], acc => acc
  | a :: as, acc =>
    let b := candL.getD a 0
    let k := keyOfC sup b
    let direct := if appendOnly t a then children.any (· = a) else mem (insertSorted a t)
    let acc :=
      match acc.find? (fun e => e.1 = k) with
      | some _ => acc.map fun e => if e.1 = k then (e.1, e.2.1, e.2.2 || direct) else e
      | none => acc ++ [(k, a, direct)]
    classTable candL sup mem t children as acc


def bitSet (m i : ℕ) : ℕ := m ||| (1 <<< i)

def bitTest (m i : ℕ) : Bool := decide (((m >>> i) &&& 1) = 1)

/-- Exact first-in-class table using two 16-bit-key bitsets instead of quadratic
association-list scans.  Keys are injective because `keyOf` packs the 13-bit
support intersection in high bits and the small outside cardinality in low bits. -/
def classTableFast (candL : List ℕ) (sup : ℕ) (mem : List ℕ → Bool) (t children : List ℕ) :
    List ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × Bool)
  | [], _, directMask, acc => acc.reverse.map fun ka => (ka.1, ka.2, bitTest directMask ka.1)
  | a :: as, seenMask, directMask, acc =>
    let b := candL.getD a 0
    let k := keyOfC sup b
    let direct := if appendOnly t a then children.any (· = a) else mem (insertSorted a t)
    let bit := 1 <<< k
    if bitTest seenMask k then
      classTableFast candL sup mem t children as seenMask (if direct then directMask ||| bit else directMask) acc
    else
      classTableFast candL sup mem t children as (seenMask ||| bit) (if direct then directMask ||| bit else directMask) ((k,a) :: acc)

def strictSorted (t : List ℕ) : Bool :=
  (t.zip t.tail).all fun xy => xy.1 < xy.2

def consumeWits (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (it : NTree) (bs : List ℕ) (t : List ℕ) (ib : ℕ) :
    List (ℕ × ℕ × Bool) → BS → Bool × BS
  | [], s => (true, s)
  | (_, a, direct) :: cs, s =>
    if direct then consumeWits core candL perms mem it bs t ib cs s
    else
      let (pid, s1) := get s ib
      let packed := perms.getD pid 0
      let child := insertSorted a t
      let ct := witnessTarget it candL packed child
      -- The permutation table is validated separately to fix the core, and the inverse
      -- candidate-index tree makes `ct` the exact relabeled child.  Hence the per-witness
      -- work is only membership of that deterministic target; no quadratic/block-bitset
      -- recheck is needed here.
      if mem ct then
        consumeWits core candL perms mem it bs t ib cs s1
      else (false, s1)

/-- Candidate-wise v9 witness consumption: every non-direct legal candidate consumes
its own permutation index; no runtime unused-equivalence grouping is needed. -/
def consumeCandidatesV9 (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (it : NTree) (t children : List ℕ) (ib : ℕ) :
    List ℕ → BS → Bool × BS
  | [], s => (true, s)
  | a :: as, s =>
    let child := insertSorted a t
    let direct := if appendOnly t a then children.any (· = a) else mem child
    if direct then consumeCandidatesV9 core candL perms mem it t children ib as s
    else
      let (pid, s1) := get s ib
      let packed := perms.getD pid 0
      let ct := witnessTarget it candL packed child
      if mem ct then consumeCandidatesV9 core candL perms mem it t children ib as s1 else (false, s1)

abbrev MNode := List ℕ × ℕ × ℕ

mutual
def parseChildrenM (candL : List ℕ) (ftab width : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → BS → List MNode × BS
  | 0, _, _, _, _, _, s => ([], s)
  | _, 0, _, _, _, _, s => ([], s)
  | fuel+1, cnt+1, cbits, t, cst, forb, s =>
    let (idx, s1) := get s cbits
    let b := candL.getD idx 0
    let fb := bits ftab (idx*width) width
    let bc := costof (popc b)
    let valid := appendOnly t idx && decide (idx < candL.length) &&
      decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
    let cst2 := if valid then cst + bc else 999
    let forb2 := if valid then forb ||| fb else forb
    let (here, s2) := parseNodeM candL ftab width fuel cbits (t ++ [idx]) cst2 forb2 s1
    let (rest, s3) := parseChildrenM candL ftab width fuel cnt cbits t cst forb s2
    (here ++ rest, s3)

def parseNodeM (candL : List ℕ) (ftab width : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ → BS → List MNode × BS
  | 0, _, t, cst, forb, s => ([(t,cst,forb)], s)
  | fuel+1, cbits, t, cst, forb, s =>
    let (flag, s1) := get s 1
    if flag = 0 then ([(t,cst,forb)], s1)
    else
      let (cnt, s2) := get s1 7
      let (children, s3) := parseChildrenM candL ftab width fuel cnt cbits t cst forb s2
      ((t,cst,forb) :: children, s3)
end

def legalMaskF (allMask m3 m4 m5 forb cst : ℕ) : ℕ :=
  costMask m3 m4 m5 (23 - cst) &&& (allMask ^^^ forb)

/-- Production-shaped candidate-wise witness consumption using fixed-width packed
candidate, inverse-candidate, permutation, and trie tables.  The inverse lookup is
reverse-checked so invalid images cannot alias candidate zero. -/
def consumeCandidatesV9T (candM candT ncand permlib headers entries : ℕ) (t : List ℕ) (ib np : ℕ) :
    List ℕ → BS → Bool × BS
  | [], s => (true, s)
  | a :: as, s =>
    let child := insertSorted a t
    if memT headers entries child 0 then consumeCandidatesV9T candM candT ncand permlib headers entries t ib np as s
    else
      let (pid, s1) := get s ib
      let perm := bits permlib (pid*52) 52
      if decide (pid < np) && memT headers entries (insSortP (imageTupleS candM candT ncand perm child)) 0 then
        consumeCandidatesV9T candM candT ncand permlib headers entries t ib np as s1
      else (false, s1)

def checkNodeStreamV9T (core candL : List ℕ) (candM candT ncand permlib headers entries : ℕ)
    (ftab : List ℕ) (allMask coreMask m3 m4 m5 : ℕ) (ib np : ℕ)
    (t : List ℕ) (s : BS) : Bool × BS :=
  let bs := blocksOf core candL t
  let cst := costL bs
  if !(wfBlocks bs) || !(strictSorted t) || !(t.all (· < candL.length)) || 5 < t.length || 23 < cst then (false, s)
  else
    let legal := enumBits (legalMask allMask coreMask m3 m4 m5 ftab t cst)
    consumeCandidatesV9T candM candT ncand permlib headers entries t ib np legal s

def checkNodesStreamV9T (core candL : List ℕ) (candM candT ncand permlib headers entries : ℕ)
    (ftab : List ℕ) (allMask coreMask m3 m4 m5 : ℕ) (ib np : ℕ) :
    List (List ℕ) → BS → Bool × BS
  | [], s => (true, s)
  | t :: ts, s =>
    match checkNodeStreamV9T core candL candM candT ncand permlib headers entries ftab allMask coreMask m3 m4 m5 ib np t s with
    | (false, s1) => (false, s1)
    | (true, s1) => checkNodesStreamV9T core candL candM candT ncand permlib headers entries ftab allMask coreMask m3 m4 m5 ib np ts s1

def checkNodeStreamV9M (candM candT ncand permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np : ℕ) (nd : MNode) (s : BS) : Bool × BS :=
  let t := nd.1; let cst := nd.2.1; let forb := nd.2.2
  if 23 < cst then (false, s)
  else
    let legal := enumBits (legalMaskF allMask m3 m4 m5 forb cst)
    consumeCandidatesV9T candM candT ncand permlib headers entries t ib np legal s

def checkNodesStreamV9M (candM candT ncand permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np : ℕ) :
    List MNode → BS → Bool × BS
  | [], s => (true, s)
  | nd :: ts, s =>
    match checkNodeStreamV9M candM candT ncand permlib headers entries allMask m3 m4 m5 ib np nd s with
    | (false, s1) => (false, s1)
    | (true, s1) => checkNodesStreamV9M candM candT ncand permlib headers entries allMask m3 m4 m5 ib np ts s1


set_option maxHeartbeats 800000 in
mutual
def valChildrenT (candM ftab width inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → BS → Bool × BS
  | 0, _, _, _, _, _, _, s => (true, s)
  | count+1, base, i, t, fuel, cst, forb, s =>
    let ent := bits entries ((base+i)*24) 24
    let idx := ent &&& 1023
    let target := ent >>> 10
    let b := bits candM (idx*13) 13
    let fb := bits ftab (idx*width) width
    let bc := costof (popc b)
    let valid := appendOnly t idx && decide (idx < candLen) &&
      decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
    if !valid then (false, s) else
      match valNodeT candM ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen
          fuel (t ++ [idx]) target (cst+bc) (forb ||| fb) s with
      | (false, s1) => (false, s1)
      | (true, s1) => valChildrenT candM ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen
          count base (i+1) t fuel cst forb s1

def valNodeT (candM ftab width inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → BS → Bool × BS
  | 0, _, _, _, _, s => (false, s)
  | fuel+1, t, node, cst, forb, s =>
    if 23 < cst then (false, s) else
      let legal := enumBits (legalMaskF allMask m3 m4 m5 forb cst)
      match consumeCandidatesV9T candM inv candLen permlib headers entries t ib np legal s with
      | (false, s1) => (false, s1)
      | (true, s1) =>
        let hdr := bits headers (node*24) 24
        let base := hdr &&& 16383
        let len := hdr >>> 14
        valChildrenT candM ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen
          len base 0 t fuel cst forb s1
end

inductive TravTask where
  | node : List ℕ → ℕ → ℕ → ℕ → TravTask
  | childs : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → TravTask

def permDigitMaskStep (code : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel+1, acc =>
    let x := 13 - (fuel+1)
    permDigitMaskStep code fuel (acc ||| (1 <<< dig code x))

def permDigitsOK (code : ℕ) : Bool := permDigitMaskStep code 13 0 == 8191

def coreAutOK (core : List ℕ) (code : ℕ) : Bool :=
  permDigitsOK code && setBits (core.map (imageMask code)) == setBits core

/-- Read the packed permutation library once from the bitstream, check that it matches
the static packed table exactly, and validate injectivity plus core-automorphism once per
permutation rather than per witness use. -/
def checkPermLib (core : List ℕ) (permlib : ℕ) : ℕ → ℕ → BS → Bool × BS
  | 0, _, s => (true, s)
  | fuel+1, i, s =>
    let (code, s1) := get s 52
    if code != bits permlib (i*52) 52 || !coreAutOK core code then (false, s1) else
      checkPermLib core permlib fuel (i+1) s1

/-- Explicit-stack raw-trie/bitstream validator driven by the packed static trie.
It consumes the interleaved preorder trie format (child digit followed immediately by
that child subtree), checks every digit/count against the packed table, and incrementally
validates cost/pair-conflict/canonical ordering. -/
def parseLoopT (candM ftab width headers entries : ℕ) (candLen cbits : ℕ) :
    ℕ → List TravTask → BS → Bool × BS
  | 0, work, s => (work.isEmpty, s)
  | fuel+1, work, s =>
    match work with
    | [] => (true, s)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s) else
        let hdr := bits headers (node*24) 24
        let base := hdr &&& 16383
        let len := hdr >>> 14
        let (flag, s1) := get s 1
        if flag = 0 then
          if len = 0 then parseLoopT candM ftab width headers entries candLen cbits fuel rest s1 else (false, s1)
        else
          let (cnt, s2) := get s1 7
          if cnt != len then (false, s2) else
            parseLoopT candM ftab width headers entries candLen cbits fuel
              (if len = 0 then rest else .childs len base 0 t cst forb :: rest) s2
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        parseLoopT candM ftab width headers entries candLen cbits fuel rest s
      else
        let ent := bits entries ((base+i)*24) 24
        let want := ent &&& 1023
        let target := ent >>> 10
        let (idx, s1) := get s cbits
        let b := bits candM (idx*13) 13
        let fb := bits ftab (idx*width) width
        let bc := costof (popc b)
        let valid := idx = want && appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
        if !valid then (false, s1) else
          parseLoopT candM ftab width headers entries candLen cbits fuel
            (.node (t ++ [idx]) target (cst+bc) (forb ||| fb) ::
              .childs (count-1) base (i+1) t cst forb :: rest) s1

/-- Explicit-stack depth-first traversal of the packed static trie.  This avoids
mutual/well-founded recursion entirely; the outer loop is structural reduction on fuel. -/
def travLoopT (candM ftab width inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen : ℕ) :
    ℕ → List TravTask → BS → Bool × BS
  | 0, work, s => (work.isEmpty, s)
  | fuel+1, work, s =>
    match work with
    | [] => (true, s)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s) else
        let legal := enumBits (legalMaskF allMask m3 m4 m5 forb cst)
        match consumeCandidatesV9T candM inv candLen permlib headers entries t ib np legal s with
        | (false, s1) => (false, s1)
        | (true, s1) =>
          let hdr := bits headers (node*24) 24
          let base := hdr &&& 16383
          let len := hdr >>> 14
          if len = 0 then travLoopT candM ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s1
          else travLoopT candM ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
            (.childs len base 0 t cst forb :: rest) s1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        travLoopT candM ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let b := bits candM (idx*13) 13
        let fb := bits ftab (idx*width) width
        let bc := costof (popc b)
        let valid := appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
        if !valid then (false, s) else
          travLoopT candM ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
            (.node (t ++ [idx]) target (cst+bc) (forb ||| fb) ::
              .childs (count-1) base (i+1) t cst forb :: rest) s

/-- Streaming v9 saturation validator for one node. -/
def checkNodeStreamV9 (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (it : NTree) (ftab : List ℕ) (allMask coreMask m3 m4 m5 : ℕ) (ib : ℕ)
    (t children : List ℕ) (s : BS) : Bool × BS :=
  let bs := blocksOf core candL t
  let cst := costL bs
  if !(wfBlocks bs) || !(strictSorted t) || !(t.all (· < candL.length)) || 5 < t.length || 23 < cst then (false, s)
  else
    let legal := enumBits (legalMask allMask coreMask m3 m4 m5 ftab t cst)
    consumeCandidatesV9 core candL perms mem it t children ib legal s

def checkNodesStreamV9 (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (it : NTree) (ftab : List ℕ) (allMask coreMask m3 m4 m5 : ℕ) (ib : ℕ) :
    List (List ℕ × List ℕ) → BS → Bool × BS
  | [], s => (true, s)
  | tc :: ts, s =>
    match checkNodeStreamV9 core candL perms mem it ftab allMask coreMask m3 m4 m5 ib tc.1 tc.2 s with
    | (false, s1) => (false, s1)
    | (true, s1) => checkNodesStreamV9 core candL perms mem it ftab allMask coreMask m3 m4 m5 ib ts s1

/-- Streaming v7 saturation validator for one node.  It consumes exactly the witness bits
for indirect first-in-class entries and returns false on any validation failure. -/
def checkNodeStream (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (it : NTree) (ftab : List ℕ) (allMask coreMask m3 m4 m5 : ℕ) (ib : ℕ)
    (t children : List ℕ) (s : BS) : Bool × BS :=
  let bs := blocksOf core candL t
  let cst := costL bs
  if !(wfBlocks bs) || !(strictSorted t) || !(t.all (· < candL.length)) || 5 < t.length || 23 < cst then (false, s)
  else
    let sup := supBits bs
    let legal := enumBits (legalMask allMask coreMask m3 m4 m5 ftab t cst)
    let classes := classTableFast candL sup mem t children legal 0 0 []
    consumeWits core candL perms mem it bs t ib classes s

def checkNodesStream (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (it : NTree) (ftab : List ℕ) (allMask coreMask m3 m4 m5 : ℕ) (ib : ℕ) :
    List (List ℕ × List ℕ) → BS → Bool × BS
  | [], s => (true, s)
  | tc :: ts, s =>
    match checkNodeStream core candL perms mem it ftab allMask coreMask m3 m4 m5 ib tc.1 tc.2 s with
    | (false, s1) => (false, s1)
    | (true, s1) => checkNodesStream core candL perms mem it ftab allMask coreMask m3 m4 m5 ib ts s1


/-- Candidate-wise witness consumption using packed vertex-list candidate entries.
This is the production v10 version; the older mask-scanning v9-named functions are kept
only for historical comparison. -/
def consumeCandidatesV10 (candV candT ncand permlib headers entries : ℕ) (t : List ℕ) (ib np : ℕ) :
    List ℕ → BS → Bool × BS
  | [], s => (true, s)
  | a :: as, s =>
    let child := insertSorted a t
    if memT headers entries child 0 then consumeCandidatesV10 candV candT ncand permlib headers entries t ib np as s
    else
      let (pid, s1) := get s ib
      let perm := bits permlib (pid*52) 52
      if decide (pid < np) && memT headers entries (insSortP (imageTupleV candV candT ncand perm child)) 0 then
        consumeCandidatesV10 candV candT ncand permlib headers entries t ib np as s1
      else (false, s1)


def consumeMaskV10Fueled (candV candT ncand permlib headers entries : ℕ) (t : List ℕ) (ib np : ℕ) :
    ℕ → ℕ → BS → Bool × BS
  | 0, _, s => (false, s)
  | fuel+1, mask, s =>
    if mask = 0 then (true, s)
    else
      let lb := lowbit mask
      let a := Nat.log2 lb
      let child := insertSorted a t
      if memT headers entries child 0 then
        consumeMaskV10Fueled candV candT ncand permlib headers entries t ib np fuel (mask &&& (mask - 1)) s
      else
        let (pid, s1) := get s ib
        let perm := bits permlib (pid*52) 52
        if decide (pid < np) && memT headers entries (insSortP (imageTupleV candV candT ncand perm child)) 0 then
          consumeMaskV10Fueled candV candT ncand permlib headers entries t ib np fuel (mask &&& (mask - 1)) s1
        else (false, s1)

/-- Explicit-stack saturation traversal using fast packed vertex-list candidate entries. -/
def travLoopV10 (candM candV ftab width inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen : ℕ) :
    ℕ → List TravTask → BS → Bool × BS
  | 0, work, s => (work.isEmpty, s)
  | fuel+1, work, s =>
    match work with
    | [] => (true, s)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s) else
        let legal := legalMaskF allMask m3 m4 m5 forb cst
        match consumeMaskV10Fueled candV inv candLen permlib headers entries t ib np (candLen+1) legal s with
        | (false, s1) => (false, s1)
        | (true, s1) =>
          let hdr := bits headers (node*24) 24
          let base := hdr &&& 16383
          let len := hdr >>> 14
          if len = 0 then travLoopV10 candM candV ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s1
          else travLoopV10 candM candV ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
            (.childs len base 0 t cst forb :: rest) s1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        travLoopV10 candM candV ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let b := bits candM (idx*13) 13
        let fb := bits ftab (idx*width) width
        let bc := costof (popc b)
        let valid := appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
        if !valid then (false, s) else
          travLoopV10 candM candV ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
            (.node (t ++ [idx]) target (cst+bc) (forb ||| fb) ::
              .childs (count-1) base (i+1) t cst forb :: rest) s



/-! Pair-column production variants. -/

/-- Explicit-stack raw-trie/bitstream validator driven by the packed static trie.
It consumes the interleaved preorder trie format (child digit followed immediately by
that child subtree), checks every digit/count against the packed table, and incrementally
validates cost/pair-conflict/canonical ordering. -/
def parseLoopTP (candM candV pairT headers entries : ℕ) (candLen cbits : ℕ) :
    ℕ → List TravTask → BS → Bool × BS
  | 0, work, s => (work.isEmpty, s)
  | fuel+1, work, s =>
    match work with
    | [] => (true, s)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s) else
        let hdr := bits headers (node*24) 24
        let base := hdr &&& 16383
        let len := hdr >>> 14
        let (flag, s1) := get s 1
        if flag = 0 then
          if len = 0 then parseLoopTP candM candV pairT headers entries candLen cbits fuel rest s1 else (false, s1)
        else
          let (cnt, s2) := get s1 7
          if cnt != len then (false, s2) else
            parseLoopTP candM candV pairT headers entries candLen cbits fuel
              (if len = 0 then rest else .childs len base 0 t cst forb :: rest) s2
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        parseLoopTP candM candV pairT headers entries candLen cbits fuel rest s
      else
        let ent := bits entries ((base+i)*24) 24
        let want := ent &&& 1023
        let target := ent >>> 10
        let (idx, s1) := get s cbits
        let b := bits candM (idx*13) 13
        let fb := conflictMask pairT candLen (bits candV (idx*24) 24)
        let bc := costof (popc b)
        let valid := idx = want && appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
        if !valid then (false, s1) else
          parseLoopTP candM candV pairT headers entries candLen cbits fuel
            (.node (t ++ [idx]) target (cst+bc) (forb ||| fb) ::
              .childs (count-1) base (i+1) t cst forb :: rest) s1


/-- Explicit-stack saturation traversal using fast packed vertex-list candidate entries. -/
def travLoopV10P (candM candV pairT inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen : ℕ) :
    ℕ → List TravTask → BS → Bool × BS
  | 0, work, s => (work.isEmpty, s)
  | fuel+1, work, s =>
    match work with
    | [] => (true, s)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s) else
        let legal := legalMaskF allMask m3 m4 m5 forb cst
        match consumeMaskV10Fueled candV inv candLen permlib headers entries t ib np (candLen+1) legal s with
        | (false, s1) => (false, s1)
        | (true, s1) =>
          let hdr := bits headers (node*24) 24
          let base := hdr &&& 16383
          let len := hdr >>> 14
          if len = 0 then travLoopV10P candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s1
          else travLoopV10P candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
            (.childs len base 0 t cst forb :: rest) s1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        travLoopV10P candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let b := bits candM (idx*13) 13
        let fb := conflictMask pairT candLen (bits candV (idx*24) 24)
        let bc := costof (popc b)
        let valid := appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
        if !valid then (false, s) else
          travLoopV10P candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
            (.node (t ++ [idx]) target (cst+bc) (forb ||| fb) ::
              .childs (count-1) base (i+1) t cst forb :: rest) s



/-- Explicit-stack task state carrying the current 13-vertex support mask for
exact-support-target saturation validation. -/
inductive TravTaskTS where
  | node : List ℕ → ℕ → ℕ → ℕ → ℕ → TravTaskTS
  | childs : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → TravTaskTS

/-- Necessary viability condition for reaching exact support `target` within cost23.
`sup` is the 13-bit support mask, not its cardinality. -/
def viableSupport (target sup cst : ℕ) : Bool :=
  decide (popc sup ≤ target) && decide (target ≤ popc sup + 3*((23-cst)/2))


/-- Sparse inverse lookup with reverse validation. -/
def lookupSparseInv (candM sparseInv ncand mask : ℕ) : ℕ :=
  let idx := bits sparseInv (mask*10) 10
  if decide (idx < ncand) && bits candM (idx*13) 13 = mask then idx else 1023

/-- Packed-entry tuple transform using sparse inverse lookup with reverse validation. -/
def imageTupleVSp (candM candV candT ncand perm : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let ent := bits candV (x*24) 24
    let im := imagePacked perm ent
    lookupSparseInv candM candT ncand im :: imageTupleVSp candM candV candT ncand perm xs

/-- Target-aware candidate-loop fused with set-bit enumeration.  Infeasible child
extensions are skipped without consuming witness bits; this is sound only for the
exact-support leaf because such extensions cannot occur there. -/
def consumeMaskV10Target (candM candV candT ncand permlib headers entries : ℕ)
    (t : List ℕ) (ib np cst sup target : ℕ) :
    ℕ → ℕ → BS → Bool × BS
  | 0, _, s => (false, s)
  | fuel+1, mask, s =>
    if mask = 0 then (true, s)
    else
      let lb := lowbit mask
      let a := Nat.log2 lb
      let bm := bits candM (a*13) 13
      let csup := sup ||| bm
      let ccst := cst + costof (popc bm)
      if !viableSupport target csup ccst then
        consumeMaskV10Target candM candV candT ncand permlib headers entries t ib np cst sup target fuel (mask &&& (mask - 1)) s
      else
        let child := insertSorted a t
        if memT headers entries child 0 then
          consumeMaskV10Target candM candV candT ncand permlib headers entries t ib np cst sup target fuel (mask &&& (mask - 1)) s
        else
          let (pid, s1) := get s ib
          let perm := bits permlib (pid*52) 52
          if decide (pid < np) && memT headers entries (insSortP (imageTupleVSp candM candV candT ncand perm child)) 0 then
            consumeMaskV10Target candM candV candT ncand permlib headers entries t ib np cst sup target fuel (mask &&& (mask - 1)) s1
          else (false, s1)

/-- Pair-column production saturation traversal specialized to an exact support target. -/
def travLoopV10Target (candM candV pairT inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen target : ℕ) :
    ℕ → List TravTaskTS → BS → Bool × BS
  | 0, work, s => (work.isEmpty, s)
  | fuel+1, work, s =>
    match work with
    | [] => (true, s)
    | .node t node cst forb sup :: rest =>
      if 23 < cst || !viableSupport target sup cst then (false, s) else
        let legal := legalMaskF allMask m3 m4 m5 forb cst
        match consumeMaskV10Target candM candV inv candLen permlib headers entries t ib np cst sup target (candLen+1) legal s with
        | (false, s1) => (false, s1)
        | (true, s1) =>
          let hdr := bits headers (node*24) 24
          let base := hdr &&& 16383
          let len := hdr >>> 14
          if len = 0 then travLoopV10Target candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen target fuel rest s1
          else travLoopV10Target candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen target fuel
            (.childs len base 0 t cst forb sup :: rest) s1
    | .childs count base i t cst forb sup :: rest =>
      if count = 0 then
        travLoopV10Target candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen target fuel rest s
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let targetNode := ent >>> 10
        let b := bits candM (idx*13) 13
        let fb := conflictMask pairT candLen (bits candV (idx*24) 24)
        let bc := costof (popc b)
        let ccst := cst+bc
        let csup := sup ||| b
        let valid := appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (ccst ≤ 23) && decide (t.length < 5) &&
          viableSupport target csup ccst
        if !valid then (false, s) else
          travLoopV10Target candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen target fuel
            (.node (t ++ [idx]) targetNode ccst (forb ||| fb) csup ::
              .childs (count-1) base (i+1) t cst forb sup :: rest) s


def imageVertices (perm : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.lor (Nat.shiftLeft 1 (dig perm x)) (imageVertices perm xs)

def memNatL : ℕ → List ℕ → Bool
  | _, [] => false
  | x, y :: ys => x = y || memNatL x ys

/-- Fast core-automorphism check: iterate only the actual vertices of each core block. -/
def coreAutoOKFast (coreMasks : List ℕ) (coreVerts : List (List ℕ)) (perm : ℕ) : Bool :=
  permDigitsOK perm && (coreVerts.zip coreMasks).all fun (vs,_m0) =>
    memNatL (imageVertices perm vs) coreMasks

/-- Fast packed permutation-library validation. -/
def checkPermLibFast (coreMasks : List ℕ) (coreVerts : List (List ℕ)) (permlib : ℕ) : ℕ → ℕ → BS → Bool × BS
  | 0, _, s => (true, s)
  | fuel+1, i, s =>
    let (code, s1) := get s 52
    if code != bits permlib (i*52) 52 || !coreAutoOKFast coreMasks coreVerts code then (false, s1) else
      checkPermLibFast coreMasks coreVerts permlib fuel (i+1) s1


end E19V7Stream
