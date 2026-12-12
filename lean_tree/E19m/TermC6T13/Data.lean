import E19m.TerminalCompute
import E19m.CertC6T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC6T13

def nodeBits : Nat := 4593239274353678352384
def candBits : Nat := 263631657060509031239415656330196689352750357051045443892155366879165596405602928455343599514948688566936761534811643766403027134754649133109364171713019347205095208093867103031725286085403820939155023122514772034478320807396762600108056335911908047997886447696455959787325885763425372896865756985212605377138011774922206516260168032117442233583359167155316074608972053088397042641069992887310655775938078715400477951704257903043067642112029264576689812192624692
def termBits : Nat := 332111469096333957841495310882352010783224175389697629596404743667712
def nodeCount : Nat := 2
def candCount : Nat := 96
def target : Nat := 13
def core : List Nat := E19CertC6T13.CORE
def candL : List Nat := E19CertC6T13.CAND
def nodesList : List (List Nat) := E19CertC6T13.nodesList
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

end E19TermC6T13
