import E19m.TerminalCompute
import E19m.CertC3T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC3T12

def nodeBits : Nat := 2674777890687884984320
def candBits : Nat := 3591699108995972240525715112966061044214850074474522072369486672584545031230076630547533751630908991998734222776562135769261839515066700402645702364962076187797981445598005512752057781708233430774796671978701983448169946594489082630433751676568585135886232104972747731861693227916667226228183124017572632449704430656897382762262478813039902610054503826459683708047925619420237598517542165555465963486822177394895017158184005308275872997625800556377642631220
def termBits : Nat := 252778450702477416162671260803145021433048016513122214376185679314944
def nodeCount : Nat := 2
def candCount : Nat := 95
def target : Nat := 12
def core : List Nat := E19CertC3T12.CORE
def candL : List Nat := E19CertC3T12.CAND
def nodesList : List (List Nat) := E19CertC3T12.nodesList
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

end E19TermC3T12
