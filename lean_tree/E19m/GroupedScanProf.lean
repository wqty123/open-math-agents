import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace GroupedScanBench
def keysTree : KTree := (.node 2862292681637188818747850432519 (.node 2580041748217185287158498533383 (.node 1624352037888871714936374632455 (.node 1594641476946022588338795651079 (.node 1431223418122340571361419927559 .leaf .leaf) (.node 1604545001357162709239564804103 .leaf .leaf)) (.node 1663966119146003883733146607623 (.node 1624352642351808543848726208519 .leaf .leaf) .leaf)) (.node 2733546313088572441245989937159 (.node 2654318154228443286102085935111 (.node 2617179949395746695405472260103 .leaf .leaf) .leaf) (.node 2862292077174251989835498856455 (.node 2773160998808641438955113488391 .leaf .leaf) .leaf))) (.node 3842740588288273167555605241863 (.node 3805602387109711759308631515143 (.node 2892002638117101116433077837831 (.node 2872195597488535032034691850247 .leaf .leaf) (.node 2931616719374233285229849812999 .leaf .leaf)) (.node 3822933547659707083157219254279 (.node 3805602387220486799343063605255 .leaf .leaf) .leaf)) (.node 7625885348344395287647328870407 (.node 7611030067872970724348539379719 (.node 5234475032521068243921288765447 .leaf .leaf) .leaf) (.node 7764534636398493060885670731783 (.node 7764534632744357878436030783495 .leaf .leaf) .leaf))))
def memT (x : Nat) : Bool := klookup keysTree x
def rowP : Nat := 174706346452794268723650567
def rowL : List Nat := [7,25,42,52,76,449,578]
def colorings : List (List (List Nat)) := [[[7],[25,578],[42,449],[76],[52]],[[7],[76],[25],[42,449],[52,578]],[[76],[7],[25,578],[42,449],[52]],[[7],[25,578],[76],[42,449],[52]],[[7],[42,449],[76],[25,578],[52]],[[76],[7],[42,449],[25,578],[52]],[[7],[76],[25,578],[42,449],[52]]]
def streamX : BS := { buf := 0, bits := 0, pos := 0, rest := [
16696594760265575629441437234529423132934968208790489320752814691823903180941297749723166280926858850849186188043900727756015969205012844314385720470778615611448061034453356372733057179962925495497790363477731085203804210113766399300218683576538100678430319507040569240167944435052287538624249989989199428406754735754698014823271541835635134025450360254194383389569684227771745388140690156666755648371906029872649128193676218051617180371179334415341273345398899793373981099916718686608371937183588228588329584683866979355281011204240933584733432730275529177372705064171235324400868245736328366744363919883467704828535,
10802563913544788457619856301156317098674930296269548146556061775334720428632637308458491743087724895216980833272055177838417374191794815178864312072815119570069359693077310540585342237052710583157365195505566619837138835157059269113336390799299972429731447583657668042432780630006033515704655889948901777266710134584799826983857254390842117359347835786010210907419020183811972879077930690190252924670329999926050101895394852320079636080727809433927850059609899724797376377544001165536074545808464155271246324881013365410728227779773360996281665602064677502772281901829837838889420908132251156459204222413297179279444,
20493639932330206664491601189615663160286085356458764569281522757627706321356852569345667187727876327087568183966048096584460538769149784369651406837583818612933492375893442933477497321800761301415097380530122633365217068608704606269282127255642689494011958419540104181062479522442578880222411357086012120523769355650308731062317811114459940153341299421565720172711605547635888778681905463564444739781639759147325150076243983533855451757974656326232186826387874115742522909327462638893394820525824547273219328035960980604740506112768906145910593960547055418458523784134746865549645133737282000901490420696689024512164,
13709373546933718491836894396754465032006515156708391399022183682998873864793721848308961196103398984701405007462339453848495430731703536616985213927447245181978608549004820292819954961490463953221889902187936640976714564113529870942516884820511553866989686074172965520837949281682] }
def largeRowColorOK (k : Nat) (blocks : List Nat) (groups : List (List Nat)) : Bool :=
  blocks.all (· < 2^13) && decide (groups.length ≤ k) &&
  groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
  blocks.all (fun a => groups.any fun g => g.contains a)
def coloringsOK : Bool := colorings.all (largeRowColorOK 5 rowL)
def unionGroup (g : List Nat) : Nat := g.foldr (· ||| ·) 0
def flatUnions : List Nat := (colorings.map fun gs => gs.map unionGroup).flatten
def permTransEntries : List (Nat × Nat) := [(14242713192732135463,195866645153128980857167879),(14242711062428356647,195866645153128980857167879),(14242959524133701664,174706346452794268723650567),(14242959524132684864,175310809389623181075226631),(14242958458981812256,174706346452794268723650567),(14242958458980795456,175310809389623181075226631),(14242959524066656290,174706457227834303155740679),(14242783595835983974,174710000587976718363598855),(14208056627021580320,174706346452794268723650567),(14208056627020563520,175310809389623181075226631),(14208055561868674112,175310809389623181075226631),(14208055561869690912,174706346452794268723650567),(14208056626954534946,174706457227834303155740679),(14207880698723862630,174710000587976718363598855),(14205875195885027362,638933971959851906242912263),(11974271211845814304,174706346452794268723650567),(11974271211844797504,175310809389623181075226631),(11974270146692908096,175310809389623181075226631),(11974270146693924896,174706346452794268723650567),(11974271211778768930,174706457227834303155740679),(11974095283548096614,174710000587976718363598855),(13125890888248100966,174710000587976718363598855),(13126066816545818656,174706346452794268723650567),(11972089780709261346,638933971959851906242912263),(13056085094023858278,174710000587976718363598855),(13056261022321575968,174706346452794268723650567),(11867381089372897314,638933971959851906242912263)]
def chromExtOK (us : List Nat) (cand k payload : Nat) : Bool :=
  let c := payload &&& 7
  let wi := payload >>> 3
  decide (c < k) && ((cand &&& (us.getD (5*wi+c) 0)) == 0)
def actionOKG (us : List Nat) (memParent memTerminal : Nat → Bool) (qP depth cost : Nat)
    (cand a payload : Nat) : Bool :=
  if a = 0 then repFailOK (unpackP qP depth) payload
  else if a = 1 then k6FailOK (unpackP qP depth) payload
  else if a = 2 then connFailOK (unpackP qP depth) payload
  else if a = 3 then rmaxFailOK depth cost
  else if a = 4 then degFailOK (unpackP qP depth) cost payload
  else if a = 5 then
    let r := remainingCapacity depth cost
    let k := if r = 0 then 5 else 5 - r
    chromExtOK us cand k payload
  else if a = 6 then memParent qP
  else if a = 7 then permMaskOK payload && memParent (transKeyP payload qP depth)
  else if a = 8 then memTerminal qP
  else if a = 9 then permMaskOK payload && memTerminal (transKeyP payload qP depth)
  else false

def relabelMaskStep (w m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel+1, acc =>
    let x := 13 - (fuel+1)
    let pp := (w >>> (5*x)) &&& 31
    relabelMaskStep w m fuel (if m.testBit x then acc ||| (1 <<< pp) else acc)

def relabelMask (w m : Nat) : Nat := relabelMaskStep w m 13 0

def parentTransEntryOK (rowP depth : Nat) (e : Nat × Nat) : Bool :=
  permMaskOK e.1 && decide (e.2 = sortPacked (relabelPackedUnsorted e.1 rowP depth) depth)

def parentTransOK (rowP depth : Nat) (es : List (Nat × Nat)) : Bool :=
  es.all (parentTransEntryOK rowP depth)

def lookupParentTrans : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: es, w => if e.1 = w then e.2 else lookupParentTrans es w

def transKeyCached (es : List (Nat × Nat)) (w cand depth : Nat) : Nat :=
  insertPacked (lookupParentTrans es w) (relabelMask w cand) depth

def actionOKC (us : List Nat) (pts : List (Nat × Nat)) (memParent memTerminal : Nat → Bool) (qP depth cost : Nat)
    (cand a payload : Nat) : Bool :=
  if a = 0 then repFailOK (unpackP qP depth) payload
  else if a = 1 then k6FailOK (unpackP qP depth) payload
  else if a = 2 then connFailOK (unpackP qP depth) payload
  else if a = 3 then rmaxFailOK depth cost
  else if a = 4 then degFailOK (unpackP qP depth) cost payload
  else if a = 5 then
    let r := remainingCapacity depth cost
    let k := if r = 0 then 5 else 5 - r
    chromExtOK us cand k payload
  else if a = 6 then memParent qP
  else if a = 7 then permMaskOK payload && memParent (transKeyCached pts payload cand (depth-1))
  else if a = 8 then memTerminal qP
  else if a = 9 then permMaskOK payload && memTerminal (transKeyCached pts payload cand (depth-1))
  else false

def consumeLegalC (us : List Nat) (pts : List (Nat × Nat)) (memParent memTerminal : Nat → Bool) (rowP depth cost : Nat) :
    List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let cand := candAt si
    let q := childOfP rowP cand depth
    let qdepth := depth + 1
    let qcost := cost + costof (popc cand)
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (if a = 5 then 7 else actionPayloadWidth a)
    if actionOKC us pts memParent memTerminal q qdepth qcost cand a payload then
      consumeLegalC us pts memParent memTerminal rowP depth cost sis s2
    else (false, s2)

def consumeLegalG (us : List Nat) (memParent memTerminal : Nat → Bool) (rowP depth cost : Nat) :
    List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let cand := candAt si
    let q := childOfP rowP cand depth
    let qdepth := depth + 1
    let qcost := cost + costof (popc cand)
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (if a = 5 then 7 else actionPayloadWidth a)
    if actionOKG us memParent memTerminal q qdepth qcost cand a payload then
      consumeLegalG us memParent memTerminal rowP depth cost sis s2
    else (false, s2)

def consumeNoop : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | _ :: sis, s =>
    let (a,s1) := get s 4
    let (_,s2) := get s1 (if a = 5 then 7 else actionPayloadWidth a)
    consumeNoop sis s2

def consumeKeys : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let cand := candAt si
    let _q := childOfP rowP cand 7
    let (a,s1) := get s 4
    let (_,s2) := get s1 (if a = 5 then 7 else actionPayloadWidth a)
    consumeKeys sis s2

set_option maxHeartbeats 20000000 in
theorem prof_legal : (legalIndicesFastP rowP 7 17).length = 211 := by decide +kernel
#print axioms prof_legal
set_option maxHeartbeats 20000000 in
theorem prof_noop : (consumeNoop (legalIndicesFastP rowP 7 17) streamX).1 = true := by decide +kernel
#print axioms prof_noop
set_option maxHeartbeats 20000000 in
theorem prof_keys : (consumeKeys (legalIndicesFastP rowP 7 17) streamX).1 = true := by decide +kernel
#print axioms prof_keys
set_option maxHeartbeats 20000000 in
theorem prof_full :
    (consumeLegalC flatUnions permTransEntries memT (fun _ => false) rowP 7 17
      (legalIndicesFastP rowP 7 17) streamX).1 = true := by
  decide +kernel
#print axioms prof_full
end GroupedScanBench
