import E19m.TerminalCompute
import E19m.CertC11T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC11T12

def nodeBits : Nat := 35316587217381439605149546993163974052149950753297843532363667173371987309363200
def candBits : Nat := 16043274899143283341602038430754621032351572153112048102968531882679066091019182439270948645594525274031891215702658180152691564741626965826471925775746576235465317445399236233681848309409389151803151895268301317621602097090234962868975039012440788709315777118501812449723372244430238571847917750210177646347430598199933263320626507775346723643049091522101185500163482665915530046005346638955099178872174994680363610553207464854766743840784914418068232874220785369356
def termBits : Nat := 6482840078823223705721654181072104602175320517135071348659958309838763382942340135874773776052542308000581338599536909397378171916486420745411439261868988943387748934994578673961533440
def nodeCount : Nat := 5
def candCount : Nat := 97
def target : Nat := 12
def core : List Nat := E19CertC11T12.CORE
def candL : List Nat := E19CertC11T12.CAND
def nodesList : List (List Nat) := E19CertC11T12.nodesList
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

end E19TermC11T12
