import Mathlib
open Finset

def maskFamily (ms : List Nat) : Finset (Finset (Fin 13)) :=
  (ms.map fun m => (Finset.univ.filter fun v => (m >>> v.val) &&& 1 = 1)).toFinset

def xkey := (fun F : Finset (Finset (Fin 13)) => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let mx := fun x c => let y := (x + c) % (2 ^ 16)
let z := y ^^^ (y >>> 7)
let w := (z + (z <<< 3) + 31159) % (2 ^ 16)
w ^^^ (w >>> 5)
let vs := fun vc ec v => (vc v + (I v).sum fun a => mx (ec a) 54929) % (2 ^ 16)
let es := fun vc ec a => (ec a + a.sum fun v => mx (vc v) 52015) % (2 ^ 16)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let v4 := fun v => vs v3 e3 v
let e4 := fun a => es v3 e3 a
let fv := fun x => mx x 30731
let fe := fun x => mx x 39043 + 3 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 16) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v4 v)) +
F.sum fun a => fe (e4 a)) % (2 ^ 16))

#eval xkey (maskFamily [240,773,1057,1442,2448,3280,4238,6194,6288,6434])
#eval xkey (maskFamily [654,656,2196,2200,2249,2697,3074,3081,4385])
#eval xkey (maskFamily [402,692,1480,1538,6816])
#eval xkey (maskFamily [99,419,595,598,4202,4252,4400,4490])
#eval xkey (maskFamily [656,1107,1560,1928,2584,4356,6145,7169])
#eval xkey (maskFamily [50,642,872,916,1352,4994,5642,7178])
#eval xkey (maskFamily [769,4105,4610,5288,5296,5649,5888,6284])
#eval xkey (maskFamily [27,149,558,690,1297,2104,4139,4869,5153])
#eval xkey (maskFamily [812,1186,2211,2380,2504,4306,4674,4802,5127,5251])
#eval xkey (maskFamily [263,450,611,1571,2658,2697,4456])
#eval xkey (maskFamily [97,376,1219,2320,4656,4867,5169,6160])
#eval xkey (maskFamily [530,802,1186,2402,4617])
#eval xkey (maskFamily [57,390,680,1078,1539,4180,4612,5184])
#eval xkey (maskFamily [214,1578,2148,2218,2449,2821,3520,6179,7171])
#eval xkey (maskFamily [142,357,1417,1578,2356])
#eval xkey (maskFamily [899,2200,2944,5153,6147,6210,6340])
#eval xkey (maskFamily [346,1089,1732,2401,2634,4614,5268,6155,6432])
#eval xkey (maskFamily [610,710,2197,4996,6211])
#eval xkey (maskFamily [578,1317,2952,3092,3105,4107,4152,4744,5157,6433])
#eval xkey (maskFamily [224,569,2819,3632,3856,4390,4656,4993])
