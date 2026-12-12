import Order8ComplementScanLightHeavyBridge
import Order8ComplementScanPrefix
import Order8ComplementScanShard0
import Order8ComplementScanShard1
import Order8ComplementScanShard2
import Order8ComplementScanShard3
import Order8ComplementScanShard4
import Order8ComplementScanShard5
import Order8ComplementScanShard6
import Order8ComplementScanShard7
import Order8ComplementScanShard8
import Order8ComplementScanShard9
import Order8ComplementScanShard10
import Order8ComplementScanShard11
import Order8ComplementScanShard12
import Order8ComplementScanShard13
import Order8ComplementScanShard14
import Order8ComplementScanShard15
import Order8ComplementScanShard16
import Order8ComplementScanShard17
import Order8ComplementScanShard18
import Order8ComplementScanShard19
import Order8ComplementScanShard20
import Order8ComplementScanShard21
import Order8ComplementScanShard22
import Order8ComplementScanShard23
import Order8ComplementScanShard24
import Order8ComplementScanShard25
import Order8ComplementScanShard26
import Order8ComplementScanShard27
import Order8ComplementScanShard28
import Order8ComplementScanShard29
import Order8ComplementScanShard30
import Order8ComplementScanShard31
import Order8ComplementScanShard32
import Order8ComplementScanShard33
import Order8ComplementScanShard34
import Order8ComplementScanShard35
import Order8ComplementScanShard36
import Order8ComplementScanShard37
import Order8ComplementScanShard38
import Order8ComplementScanShard39
import Order8ComplementScanShard40
import Order8ComplementScanShard41
import Order8ComplementScanShard42
import Order8ComplementScanShard43
import Order8ComplementScanShard44
import Order8ComplementScanShard45
import Order8ComplementScanShard46
import Order8ComplementScanShard47
import Order8ComplementScanShard48
import Order8ComplementScanShard49
import Order8ComplementScanShard50
import Order8ComplementScanShard51
import Order8ComplementScanShard52
import Order8ComplementScanShard53
import Order8ComplementScanShard54
import Order8ComplementScanShard55
import Order8ComplementScanShard56
import Order8ComplementScanShard57
import Order8ComplementScanShard58
import Order8ComplementScanShard59
import Order8ComplementScanShard60
import Order8ComplementScanShard61
import Order8ComplementScanShard62
import Order8ComplementScanShard63
import Order8ComplementScanShard64
import Order8ComplementScanShard65
import Order8ComplementScanShard66
import Order8ComplementScanShard67
import Order8ComplementScanShard68
import Order8ComplementScanShard69
import Order8ComplementScanShard70
import Order8ComplementScanShard71
import Order8ComplementScanShard72
import Order8ComplementScanShard73

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8ComplementScanComposition

open Order8ComplementScanLight

def complementScanShardNode (idx : Nat) : CNode :=
  match idx with
  | 0 => complementScanShard0
  | 1 => complementScanShard1
  | 2 => complementScanShard2
  | 3 => complementScanShard3
  | 4 => complementScanShard4
  | 5 => complementScanShard5
  | 6 => complementScanShard6
  | 7 => complementScanShard7
  | 8 => complementScanShard8
  | 9 => complementScanShard9
  | 10 => complementScanShard10
  | 11 => complementScanShard11
  | 12 => complementScanShard12
  | 13 => complementScanShard13
  | 14 => complementScanShard14
  | 15 => complementScanShard15
  | 16 => complementScanShard16
  | 17 => complementScanShard17
  | 18 => complementScanShard18
  | 19 => complementScanShard19
  | 20 => complementScanShard20
  | 21 => complementScanShard21
  | 22 => complementScanShard22
  | 23 => complementScanShard23
  | 24 => complementScanShard24
  | 25 => complementScanShard25
  | 26 => complementScanShard26
  | 27 => complementScanShard27
  | 28 => complementScanShard28
  | 29 => complementScanShard29
  | 30 => complementScanShard30
  | 31 => complementScanShard31
  | 32 => complementScanShard32
  | 33 => complementScanShard33
  | 34 => complementScanShard34
  | 35 => complementScanShard35
  | 36 => complementScanShard36
  | 37 => complementScanShard37
  | 38 => complementScanShard38
  | 39 => complementScanShard39
  | 40 => complementScanShard40
  | 41 => complementScanShard41
  | 42 => complementScanShard42
  | 43 => complementScanShard43
  | 44 => complementScanShard44
  | 45 => complementScanShard45
  | 46 => complementScanShard46
  | 47 => complementScanShard47
  | 48 => complementScanShard48
  | 49 => complementScanShard49
  | 50 => complementScanShard50
  | 51 => complementScanShard51
  | 52 => complementScanShard52
  | 53 => complementScanShard53
  | 54 => complementScanShard54
  | 55 => complementScanShard55
  | 56 => complementScanShard56
  | 57 => complementScanShard57
  | 58 => complementScanShard58
  | 59 => complementScanShard59
  | 60 => complementScanShard60
  | 61 => complementScanShard61
  | 62 => complementScanShard62
  | 63 => complementScanShard63
  | 64 => complementScanShard64
  | 65 => complementScanShard65
  | 66 => complementScanShard66
  | 67 => complementScanShard67
  | 68 => complementScanShard68
  | 69 => complementScanShard69
  | 70 => complementScanShard70
  | 71 => complementScanShard71
  | 72 => complementScanShard72
  | _ => complementScanShard73

def complementScanShardFuels : List Nat :=
  [13, 13, 14, 15, 16, 17, 17, 17, 17, 17, 18, 17, 17, 18, 19, 16, 16, 17, 18, 19, 20, 22, 20, 20, 21, 22, 18, 18, 19, 20, 21, 22, 23, 18, 18, 19, 20, 21, 22, 23, 24, 17, 17, 18, 19, 20, 21, 22, 23, 24, 25, 17, 17, 18, 19, 20, 21, 22, 23, 24, 25, 20, 17, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 25]

theorem complementScanShardFuels_length : complementScanShardFuels.length = complementScanShardCount := rfl

theorem complement_scan_shard_valid_dispatch (idx fuel decided present : Nat)
    (hf : fuel = complementScanShardFuels.getD idx 0)
    (hst : (decided,present) = complementScanShardStates.getD idx (0,0))
    (hi : idx < complementScanShardCount) :
    validCNode fuel decided present (complementScanShardNode idx) = true := by
  have hi28 : idx < 74 := by simpa [complementScanShardCount] using hi
  interval_cases idx
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard0_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard1_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard2_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard3_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard4_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard5_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard6_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard7_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard8_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard9_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard10_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard11_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard12_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard13_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard14_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard15_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard16_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard17_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard18_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard19_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard20_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard21_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard22_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard23_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard24_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard25_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard26_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard27_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard28_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard29_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard30_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard31_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard32_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard33_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard34_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard35_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard36_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard37_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard38_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard39_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard40_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard41_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard42_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard43_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard44_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard45_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard46_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard47_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard48_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard49_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard50_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard51_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard52_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard53_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard54_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard55_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard56_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard57_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard58_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard59_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard60_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard61_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard62_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard63_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard64_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard65_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard66_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard67_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard68_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard69_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard70_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard71_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard72_valid
  · simp [complementScanShardFuels, complementScanShardStates, complementScanShardNode] at hf hst ⊢
    subst fuel
    rcases hst with ⟨hd,hp⟩
    subst decided
    subst present
    exact complement_scan_shard73_valid

def expandCPrefix : CPrefix → CNode
  | .terminal node => node
  | .shard idx => complementScanShardNode idx
  | .branch edge absent present =>
      CNode.branch edge (expandCPrefix absent) (expandCPrefix present)

def validCPrefixStates : Nat → Nat → Nat → CPrefix → Bool
  | 0, _, _, _ => false
  | fuel+1, decided, present, node =>
      match node with
      | .terminal leaf => validCNode (fuel+1) decided present leaf
      | .shard idx =>
          let st := complementScanShardStates.getD idx (0,0)
          decide (idx < complementScanShardCount) &&
            (fuel+1 == complementScanShardFuels.getD idx 0) &&
            (decided == st.1) && (present == st.2)
      | .branch e absent childPresent =>
          if decide (e < 28) && !decided.testBit e then
            let d2 := decided ||| (1 <<< e)
            validCPrefixStates fuel d2 present absent &&
              validCPrefixStates fuel d2 (present ||| (1 <<< e)) childPresent
          else false

theorem complement_scan_prefix_states_valid :
    validCPrefixStates 29 0 0 complementScanPrefixTree = true := by
  decide +kernel

theorem validCNode_expand_of_validCPrefixStates :
    ∀ fuel decided present pref,
      validCPrefixStates fuel decided present pref = true →
      validCNode fuel decided present (expandCPrefix pref) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro decided present pref h
      cases pref <;> simp [validCPrefixStates] at h
  | succ fuel ih =>
      intro decided present pref h
      cases pref with
      | terminal node =>
          simpa [validCPrefixStates, expandCPrefix] using h
      | shard idx =>
          simp [validCPrefixStates] at h
          obtain ⟨⟨⟨hi, hf⟩, hd⟩, hp⟩ := h
          exact complement_scan_shard_valid_dispatch idx (fuel+1) decided present hf
            (Prod.ext hd hp) hi
      | branch e absent childPresent =>
          cases hcond : (decide (e < 28) && !decided.testBit e)
          · simp [validCPrefixStates, hcond] at h
          · simp [validCPrefixStates, hcond] at h
            obtain ⟨ha,hp⟩ := h
            have ha' := ih (decided ||| (1 <<< e)) present absent ha
            have hp' := ih (decided ||| (1 <<< e)) (present ||| (1 <<< e)) childPresent hp
            simp [expandCPrefix, validCNode, hcond, ha', hp']

theorem complement_scan_root_valid_light :
    validCNode 29 0 0 (expandCPrefix complementScanPrefixTree) = true :=
  validCNode_expand_of_validCPrefixStates 29 0 0 complementScanPrefixTree
    complement_scan_prefix_states_valid

def complementScanRootNodeHeavy : Order8ComplementBitmask.CNode :=
  Order8ComplementScanBridge.lightNodeToHeavy (expandCPrefix complementScanPrefixTree)

theorem complement_scan_root_valid_heavy :
    Order8ComplementBitmask.validCNode 29 0 0 complementScanRootNodeHeavy = true := by
  unfold complementScanRootNodeHeavy
  rw [← Order8ComplementScanBridge.validCNode_light_eq_heavy 29 0 0
    (expandCPrefix complementScanPrefixTree)]
  exact complement_scan_root_valid_light

#print axioms complement_scan_root_valid_heavy

end Order8ComplementScanComposition
