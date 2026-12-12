import E19m.TerminalCompute
import E19m.PackedStatic

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC10T12

def CORE : List Nat := [7,25,97,385,3585,682]
def CAND : List Nat := []
def CANDC : List (Nat × Nat) := []
def PERMCOUNT : Nat := 1
def PERMCHUNKS : List (List Nat) := [[14242959524133701664]]
def PERMS : List Nat := (List.range PERMCOUNT).map (E19FastSatTarget.permFastAt PERMCHUNKS)
def HEADERS : Nat := 0
def ENTRIES : Nat := 0
def memC (t : List Nat) : Bool := E19PackedStatic.memCat HEADERS ENTRIES t
def nodesList : List (List Nat) := [[]]

end E19CertC10T12
