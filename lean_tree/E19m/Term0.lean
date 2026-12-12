import E19m.Bridge

open Finset E19Atomic

namespace E19AtomicMask

/-! Untrusted SDR oracle (correctness irrelevant: output rechecked by `modCertOK`). -/

def covOf (bs : List ℕ) (x : ℕ) : ℕ :=
  bs.foldl (fun acc u => if u.testBit x then acc ||| u else acc) (1 <<< x)

def rotL (n m x : ℕ) : ℕ := ((m <<< x) ||| (m >>> (n - x))) &&& ((1 <<< n) - 1)

def forbOf (n : ℕ) (bs : List ℕ) (b : ℕ) : ℕ :=
  (List.range n).foldl (fun acc x =>
    if b.testBit x then acc ||| rotL n (((1 <<< n) - 1) ^^^ covOf bs x) x else acc) 0

def tryCols (j allow : ℕ) (rec : ℕ → ℕ → List ℕ → Bool × ℕ × List ℕ) :
    List ℕ → ℕ → List ℕ → Bool × ℕ × List ℕ
  | [], seen, mt => (false, seen, mt)
  | c :: cs, seen, mt =>
    if allow.testBit c && !seen.testBit c then
      let seen := seen ||| (1 <<< c)
      let o := mt.getD c 0
      if o == 0 then (true, seen, mt.set c (j + 1)) else
      match rec (o - 1) seen mt with
      | (true, s, mt') => (true, s, mt'.set c (j + 1))
      | (false, s, _) => tryCols j allow rec cs s mt
    else tryCols j allow rec cs seen mt

def aug (n : ℕ) (allows : List ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool × ℕ × List ℕ
  | 0, _, seen, mt => (false, seen, mt)
  | f + 1, j, seen, mt => tryCols j (allows.getD j 0) (aug n allows f) (List.range n) seen mt

def sdrLoop (n : ℕ) (allows : List ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | [], mt => some mt
  | j :: js, mt =>
    match aug n allows (allows.length + 1) j 0 mt with
    | (true, _, mt') => sdrLoop n allows js mt'
    | (false, _, _) => none

def packOf (mt : List ℕ) : ℕ :=
  (mt.zipIdx).foldl (fun acc ce => if ce.1 == 0 then acc else acc ||| (ce.2 <<< (5 * (ce.1 - 1)))) 0

def sdrPacked (n : ℕ) (bs : List ℕ) : Option ℕ :=
  let allows := bs.map fun b => ((1 <<< n) - 1) ^^^ forbOf n bs b
  (sdrLoop n allows (List.range bs.length) (List.replicate n 0)).map packOf

def checkType0 (n w : ℕ) (blocks : List ℕ) : Bool :=
  match sdrPacked n (blocks.map (applyMaskPos n w)) with
  | some packed => termRowOK n w blocks packed
  | none => false

theorem checkType0_sound {n w : ℕ} (hn : 0 < n) {blocks : List ℕ}
    (h : checkType0 n w blocks = true) : Colored (blocks.toFinset.image (decode n)) :=
  termRow_sound_oracle hn (fun w blocks => sdrPacked n (blocks.map (applyMaskPos n w))) h

end E19AtomicMask
