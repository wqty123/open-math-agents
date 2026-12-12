import E19m.LFCS13TD10Events
namespace LFCTEventsOnlyD10
def consumeOnly : List Nat → Nat
 |[]=>0
 |_::es=>1+consumeOnly es
def countRows : List (List Nat) → Nat
 |[]=>0
 |e::es=>consumeOnly e+countRows es
theorem evcount : countRows LFCS13TD10Events.eventRows = 793 := by decide +kernel
#print axioms evcount
end LFCTEventsOnlyD10
