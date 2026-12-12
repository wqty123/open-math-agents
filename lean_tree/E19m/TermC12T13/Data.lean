import E19m.TerminalCompute
import E19m.CertC12T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC12T13

def nodeBits : Nat := 11529215046068469760000
def candBits : Nat := 15426230210210040168783754009071126470393261168840659255067123822968725132562717007740050920372974670073242073882003283549664814444044495252597622515477674539305479209451803959185836072977963262668133828502737180050293922850509339893310063243443224052797042624925068571918691947322949583734532774549856150228578574500977270866401652106230178304713306253114243432279470068615151782780303669547550781132621326296841566175713342726242017007884180231241836219607526015028
def termBits : Nat := 196307307758574868921672462632323729317409395970860118827566568046592
def nodeCount : Nat := 2
def candCount : Nat := 97
def target : Nat := 13
def core : List Nat := E19CertC12T13.CORE
def candL : List Nat := E19CertC12T13.CAND
def nodesList : List (List Nat) := E19CertC12T13.nodesList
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

end E19TermC12T13
