import E19m.TerminalCompute
import E19m.CertC10T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC10T12

def nodeBits : Nat := 0
def candBits : Nat := 0
def termBits : Nat := 25308116075787840006473846849
def nodeCount : Nat := 1
def candCount : Nat := 0
def target : Nat := 12
def core : List Nat := E19CertC10T12.CORE
def candL : List Nat := E19CertC10T12.CAND
def nodesList : List (List Nat) := E19CertC10T12.nodesList
def term1List : List (Nat × List (Nat × Nat × Nat)) := []
def term1At (i : Nat) : Nat × List (Nat × Nat × Nat) := term1List.getD i (0, [])

def bits (x pos len : Nat) : Nat := (x >>> pos) &&& ((1 <<< len) - 1)
def nodeEntry (i : Nat) : Nat := bits nodeBits (i*64) 64
def nodeIdx (e k : Nat) : Nat := bits e (3+10*k) 10
def extStep (e : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | fuel+1, k, acc =>
    if k < bits e 0 3 then extStep e fuel (k+1) (nodeIdx e k :: acc) else acc.reverse
def extOfNode (i : Nat) : List Nat := extStep (nodeEntry i) 6 0 []
def candAt (i : Nat) : Nat := bits candBits (i*16) 16
def termEntryAt (i : Nat) : Nat := bits termBits (i*128) 128

end E19TermC10T12
