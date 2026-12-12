import E19m.TerminalCompute
import E19m.CertC7T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC7T13

def nodeBits : Nat := 10643771330530411282432
def candBits : Nat := 263631657060509031239479456982104996868247333095510058636653936545267520852965120897146602541826461592575182218412372517514146591083332914901296844468503330163221808616722186335401774662826651347184854178605239296727324303399146712197487622170541863432954320184400120119543376813267848923182490612160124032110871134166594368997460226728364997024422487779517325096203017013877297223441117091582489431404302655629684904922005066426161470402047566200112546610675756
def termBits : Nat := 245491362626875339075144582050087984318667397984008938907907391488000
def nodeCount : Nat := 2
def candCount : Nat := 96
def target : Nat := 13
def core : List Nat := E19CertC7T13.CORE
def candL : List Nat := E19CertC7T13.CAND
def nodesList : List (List Nat) := E19CertC7T13.nodesList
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

end E19TermC7T13
