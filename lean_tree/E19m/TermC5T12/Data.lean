import E19m.TerminalCompute
import E19m.CertC5T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC5T12

def nodeBits : Nat := 38095597359077028295817418772203418301710793208711522813227998913858041106399232
def candBits : Nat := 263631513393596935348190779499459822160804413844134203478735186616315641909941342390870538456385030131765738568123519439370231325295859591906058660436074874464649659523519225500201521710094272766166817251475462974586374994917943563663534048005217783774674310593165954575257823426089797944573128017478492012482152102451180482766015173300934507028542521345985605152410689462317498671600849237435746579052259858904483625398747022861068725782878635638416056801034292
def termBits : Nat := 11851158358208448350658077933371064980940031067372209867764303391936066133783558319938062801356618859324536693650726290814357292654888735038790328901956610941420871809138467521477738496
def nodeCount : Nat := 5
def candCount : Nat := 96
def target : Nat := 12
def core : List Nat := E19CertC5T12.CORE
def candL : List Nat := E19CertC5T12.CAND
def nodesList : List (List Nat) := E19CertC5T12.nodesList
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

end E19TermC5T12
