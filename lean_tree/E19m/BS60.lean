import Init
namespace E19BS60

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
      { buf := s.buf ||| (w <<< s.bits), bits := s.bits + 60, pos := s.pos, rest := ws }
    else s

def revBits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => ((x &&& 1) <<< n) ||| revBits n (x >>> 1)

/-- Read at most 60 MSB-first stream bits.  The embedded chunks store the first stream bit in bit 0. -/
def get (s : BS) (n : Nat) : Nat × BS :=
  let s := refill s
  let x := s.buf &&& ((1 <<< n) - 1)
  (x, { buf := s.buf >>> n, bits := s.bits - n, pos := s.pos + n, rest := s.rest })

def skip (s : BS) (n : Nat) : BS := (get s n).2


end E19BS60
