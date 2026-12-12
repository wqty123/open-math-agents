import Init
namespace E19BS

structure BS where
  buf : Nat
  bits : Nat
  pos : Nat
  rest : List Nat
deriving Inhabited

def refill (s : BS) : BS :=
  match s.rest with
  | [] => s
  | w :: ws =>
    if s.bits < 256 then
      { buf := s.buf ||| (w <<< s.bits), bits := s.bits + 2048, pos := s.pos, rest := ws }
    else s

def revBits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => ((x &&& 1) <<< n) ||| revBits n (x >>> 1)

/-- Read at most 256 MSB-first stream bits.  The embedded chunks store the first stream bit in bit 0. -/
def get (s : BS) (n : Nat) : Nat × BS :=
  let s := refill s
  let x := s.buf &&& ((1 <<< n) - 1)
  (x, { buf := s.buf >>> n, bits := s.bits - n, pos := s.pos + n, rest := s.rest })

def skip (s : BS) (n : Nat) : BS := (get s n).2

mutual
def parseChildren : Nat → Nat → Nat → List Nat → BS → List (List Nat) × BS
  | 0, _, _, _, s => ([], s)
  | _, 0, _, _, s => ([], s)
  | fuel+1, cnt+1, cbits, t, s =>
    let (idx, s1) := get s cbits
    let ch := t ++ [idx]
    let (here, s2) := parseNode fuel cbits ch s1
    let (rest, s3) := parseChildren fuel cnt cbits t s2
    (here ++ rest, s3)

def parseNode : Nat → Nat → List Nat → BS → List (List Nat) × BS
  | 0, _, t, s => ([t], s)
  | fuel+1, cbits, t, s =>
    let (flag, s1) := get s 1
    if flag = 0 then ([t], s1)
    else
      let (cnt, s2) := get s1 7
      let (children, s3) := parseChildren fuel cnt cbits t s2
      (t :: children, s3)
end

mutual
def parseChildrenI : Nat → Nat → Nat → List Nat → BS → List Nat × List (List Nat × List Nat) × BS
  | 0, _, _, _, s => ([], [], s)
  | _, 0, _, _, s => ([], [], s)
  | fuel+1, cnt+1, cbits, t, s =>
    let (idx, s1) := get s cbits
    let ch := t ++ [idx]
    let (here, s2) := parseNodeI fuel cbits ch s1
    let (idxs, rest, s3) := parseChildrenI fuel cnt cbits t s2
    (idx :: idxs, here ++ rest, s3)

def parseNodeI : Nat → Nat → List Nat → BS → List (List Nat × List Nat) × BS
  | 0, _, t, s => ([(t, [])], s)
  | fuel+1, cbits, t, s =>
    let (flag, s1) := get s 1
    if flag = 0 then ([(t, [])], s1)
    else
      let (cnt, s2) := get s1 7
      let (idxs, children, s3) := parseChildrenI fuel cnt cbits t s2
      ((t, idxs) :: children, s3)
end

end E19BS
