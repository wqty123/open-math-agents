namespace E19PackedStatic

def bits (x pos len : Nat) : Nat := Nat.land (Nat.shiftRight x pos) ((Nat.shiftLeft 1 len) - 1)

def searchStep (entries base : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, lo, hi, d =>
    if hi ≤ lo then 65535 else
      let ent := bits entries ((base+lo)*24) 24
      if Nat.land ent 1023 = d then (ent >>> 10) else 65535
  | fuel+1, lo, hi, d =>
    if hi ≤ lo then 65535 else
      let mid := (lo+hi)/2
      let ent := bits entries ((base+mid)*24) 24
      let md := Nat.land ent 1023
      if md = d then (ent >>> 10)
      else if d < md then searchStep entries base fuel lo mid d
      else searchStep entries base fuel (mid+1) hi d

def childOf (headers entries node d : Nat) : Nat :=
  let hdr := bits headers (node*24) 24
  let base := Nat.land hdr 16383
  let len := hdr >>> 14
  searchStep entries base 7 0 len d

def memT (headers entries : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | d :: ds, node =>
    let nxt := childOf headers entries node d
    nxt != 65535 && memT headers entries ds nxt

def dig (code j : Nat) : Nat := bits code (Nat.mul 4 j) 4

def imageMaskStep (perm B : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel+1, acc =>
    let x := 13 - (fuel+1)
    imageMaskStep perm B fuel (if Nat.land (Nat.shiftRight B x) 1 = 1 then Nat.lor acc (Nat.shiftLeft 1 (dig perm x)) else acc)

def imageMask (perm B : Nat) : Nat := imageMaskStep perm B 13 0

def insertSortedP (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x :: xs => if a ≤ x then a :: x :: xs else x :: insertSortedP a xs

def insSortP : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedP x (insSortP xs)

def imageTuple (candM inv perm : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let bm := bits candM (x*13) 13
    let im := imageMask perm bm
    bits inv (im*10) 10 :: imageTuple candM inv perm xs

def lookupCandStep (candT len mask : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, hi =>
    if hi ≤ lo then 1023 else
      let ent := bits candT (lo*24) 24
      if Nat.land ent 8191 = mask then ent >>> 13 else 1023
  | fuel+1, lo, hi =>
    if hi ≤ lo then 1023 else
      let mid := (lo+hi)/2
      let ent := bits candT (mid*24) 24
      let md := Nat.land ent 8191
      if md = mask then ent >>> 13
      else if mask < md then lookupCandStep candT len mask fuel lo mid
      else lookupCandStep candT len mask fuel (mid+1) hi

def lookupCand (candT len mask : Nat) : Nat := lookupCandStep candT len mask 10 0 len



/-- Index of an unordered vertex pair `(u,v)` with `u<v` among the 78 pairs. -/
def pairId (u v : Nat) : Nat := u*12 - (u*(u-1))/2 + (v-u-1)

/-- Inner pair-loop of packed candidate-entry conflict-mask construction. -/
def confJ (pairT nc ent i vi : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel+1, j, acc =>
    if j < bits ent 20 3 then
      let vj := dig ent j
      let row := bits pairT ((pairId vi vj)*nc) nc
      confJ pairT nc ent i vi fuel (j+1) (Nat.lor acc row)
    else acc

/-- Outer vertex-loop of packed candidate-entry conflict-mask construction. -/
def confI (pairT nc ent : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel+1, i, acc =>
    if i < bits ent 20 3 then
      let vi := dig ent i
      let acc2 := confJ pairT nc ent i vi 5 (i+1) acc
      confI pairT nc ent fuel (i+1) acc2
    else acc

/-- Candidate indices conflicting with a packed vertex-list block entry, using
78 pair columns rather than a full candidate-by-candidate conflict matrix. -/
def conflictMask (pairT nc ent : Nat) : Nat := confI pairT nc ent 5 0 0

/-- Image of a packed vertex-list candidate entry.  Entry layout is five 4-bit
vertex slots plus a 3-bit count at bit20; only the actual block vertices are scanned. -/
def imagePackedStep (perm ent : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel+1, acc =>
    let j := 5 - (fuel+1)
    if j < bits ent 20 3 then
      imagePackedStep perm ent fuel (Nat.lor acc (Nat.shiftLeft 1 (dig perm (bits ent (4*j) 4))))
    else imagePackedStep perm ent fuel acc

def imagePacked (perm ent : Nat) : Nat := imagePackedStep perm ent 5 0

def imageTupleV (candV candT ncand perm : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let ent := bits candV (x*24) 24
    let im := imagePacked perm ent
    lookupCand candT ncand im :: imageTupleV candV candT ncand perm xs

def imageTupleS (candM candT ncand perm : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let bm := bits candM (x*13) 13
    let im := imageMask perm bm
    lookupCand candT ncand im :: imageTupleS candM candT ncand perm xs

def imageTupleRev (candM inv perm : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    let bm := bits candM (x*13) 13
    let im := imageMask perm bm
    let ix := bits inv (im*10) 10
    if bits candM (ix*13) 13 != im then none
    else match imageTupleRev candM inv perm xs with
      | some rest => some (ix :: rest)
      | none => none


def digitE (ent : Nat) : Nat := Nat.land ent 1023
def targetE (ent : Nat) : Nat := Nat.shiftRight ent 10

/-- All packed entries at a node, in stored order. -/
def childEntries (headers entries node : Nat) : List Nat :=
  let hdr := bits headers (node*24) 24
  let base := hdr &&& 16383
  let len := hdr >>> 14
  (List.range len).map fun i => bits entries ((base+i)*24) 24

/-- Depth-bounded catalog of all packed-trie paths. -/
def collectFrom (headers entries : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | fuel+1, node =>
    [] :: (childEntries headers entries node).flatMap fun e =>
      (collectFrom headers entries fuel (targetE e)).map fun tail => digitE e :: tail

/-- Runtime catalog membership used for soundness. -/
def memCat (headers entries : Nat) (t : List Nat) : Bool :=
  decide (t.length ≤ 5) && memT headers entries t 0

def collectCatalog (headers entries : Nat) : List (List Nat) := collectFrom headers entries 5 0

end E19PackedStatic
