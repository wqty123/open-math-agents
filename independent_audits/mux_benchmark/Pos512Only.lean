import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace MuxBench
def bn (full x : Nat) : Nat := full ^^^ x
def evens : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: _y :: xs => x :: evens xs
def odds : List Nat → List Nat
  | [] => []
  | [_x] => []
  | _x :: y :: xs => y :: odds xs
def muxBitTree (full bit : Nat) : List Nat → List Nat → Nat
  | table, [] => if (table.getD 0 0).testBit bit then full else 0
  | table, b :: bs =>
      ((bn full b) &&& muxBitTree full bit (evens table) bs) |||
      (b &&& muxBitTree full bit (odds table) bs)
def muxTablePlanes (full outbits : Nat) (table idxbits : List Nat) : List Nat :=
  (List.range outbits).map fun ob => muxBitTree full ob table idxbits
def laneIndex (idxbits : List Nat) (lane : Nat) : Nat :=
  (List.range idxbits.length).foldl (fun acc b => acc + (if (idxbits.getD b 0).testBit lane then 1 <<< b else 0)) 0
def positionalChecksum (width : Nat) (table idxbits : List Nat) : Nat :=
  (List.range width).foldl (fun acc lane => acc + table.getD (laneIndex idxbits lane) 0) 0
def width : Nat := 512
def full : Nat := (1 <<< width) - 1
def table : List Nat := [2201,1033,4179,1931,8117,7364,7737,6219,3439,1537,7993,464,6386,7090,34,7297,4363,3748,1674,5200,501,365,416,150,6245,3548,6915,475,3632,7174,8123,3818,5663,3782,3584,7530,4747,352,6818,1638,3045,4856,1980,5450,6915,3110,4970,4655,8181,6444,565,7868,3977,6623,6788,2834,6014,6139,1416,7191,1768,2682,6443,6070]
def idxbits : List Nat := [0xd5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5ab56ad5,0x993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c993264c99,0x1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e,0xe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe03f80fe0,0xaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa9555aaa,0xccd9993332666cccd9993332666cccd9993332666cccd9993332666cccd9993332666cccd9993332666cccd9993332666cccd9993332666cccd9993332666ccc]
def expectedPlanes : List Nat := [0xb371bb1c270990b371bb1c270990b371bb1c270990b371bb1c270990b371bb1c270990b371bb1c270990b371bb1c270990b371bb1c270990b371bb1c270990b3,0x915958fb13ae3f915958fb13ae3f915958fb13ae3f915958fb13ae3f915958fb13ae3f915958fb13ae3f915958fb13ae3f915958fb13ae3f915958fb13ae3f91,0xaac8d1034a19eaaac8d1034a19eaaac8d1034a19eaaac8d1034a19eaaac8d1034a19eaaac8d1034a19eaaac8d1034a19eaaac8d1034a19eaaac8d1034a19eaaa,0x51d13aaa37795451d13aaa37795451d13aaa37795451d13aaa37795451d13aaa37795451d13aaa37795451d13aaa37795451d13aaa37795451d13aaa37795451,0xc247752a0594c9c247752a0594c9c247752a0594c9c247752a0594c9c247752a0594c9c247752a0594c9c247752a0594c9c247752a0594c9c247752a0594c9c2,0x669da1e39bcbcd669da1e39bcbcd669da1e39bcbcd669da1e39bcbcd669da1e39bcbcd669da1e39bcbcd669da1e39bcbcd669da1e39bcbcd669da1e39bcbcd66,0x760395ab507925760395ab507925760395ab507925760395ab507925760395ab507925760395ab507925760395ab507925760395ab507925760395ab50792576,0x4b23d988edd2e94b23d988edd2e94b23d988edd2e94b23d988edd2e94b23d988edd2e94b23d988edd2e94b23d988edd2e94b23d988edd2e94b23d988edd2e94b,0x793911ab1bd9c0793911ab1bd9c0793911ab1bd9c0793911ab1bd9c0793911ab1bd9c0793911ab1bd9c0793911ab1bd9c0793911ab1bd9c0793911ab1bd9c07,0x4945a9b72bc6ec4945a9b72bc6ec4945a9b72bc6ec4945a9b72bc6ec4945a9b72bc6ec4945a9b72bc6ec4945a9b72bc6ec4945a9b72bc6ec4945a9b72bc6ec49,0x816d27877978ea816d27877978ea816d27877978ea816d27877978ea816d27877978ea816d27877978ea816d27877978ea816d27877978ea816d27877978ea81,0xb8bcb1b07d9ee3b8bcb1b07d9ee3b8bcb1b07d9ee3b8bcb1b07d9ee3b8bcb1b07d9ee3b8bcb1b07d9ee3b8bcb1b07d9ee3b8bcb1b07d9ee3b8bcb1b07d9ee3b8,0xf8f13d1253a2dff8f13d1253a2dff8f13d1253a2dff8f13d1253a2dff8f13d1253a2dff8f13d1253a2dff8f13d1253a2dff8f13d1253a2dff8f13d1253a2dff8]
theorem positional_ok : positionalChecksum width table idxbits = 2294523 := by decide
end MuxBench
