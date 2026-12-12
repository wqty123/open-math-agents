import E19m.LowcliqueKeyTree

set_option maxHeartbeats 20000000
set_option maxRecDepth 1000000

open E19LowcliqueKeyTree

namespace LFCS13KCatD2

def parentTargetsKeyTree : KeyTree := (.node 8 32346677255 (.node 4 15099699207 (.node 2 6576873479 (.node 1 6509764615 (.node 0 2818777095 .empty .empty) .empty) (.node 3 7113744391 .empty .empty)) (.node 6 15703678983 (.node 5 15166808071 .empty .empty) (.node 7 32279568391 .empty .empty))) (.node 12 30199455751 (.node 10 13556457479 (.node 9 13422239751 .empty .empty) (.node 11 30132346887 .empty .empty)) (.node 14 30736326663 (.node 13 30602108935 .empty .empty) (.node 15 64492085255 .empty .empty))))

def terminalTargetsKeyTree : KeyTree := .empty

def targetBits : Nat := 5

end LFCS13KCatD2
