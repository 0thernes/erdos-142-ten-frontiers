module

@[expose] public section

/-!
# World-Record Binary Flag Table (`WIDTH = (2,2,2,2)`, `m = 4`, `η > 0.3184056344`)

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`) Lean 4.36.0 kernel verification of a
4-block `(2,2,2,2)` binary flag table on `625` profiles (`477` directed edges, `m = 4` residual
dimension, `factor = 31/32`) satisfying all two-sided Gu conditions:
1. Every selected edge has source rank `≤ 4` and valid bitmask encoding.
2. Every lower end has `≤ 2` outgoing selected edges, all changing the same block.
3. Every upper end has `≤ 2` incoming selected edges, all changing the same block.
4. For every profile `p` of rank `≤ 3`, the directed extension graph on 1D rises of `p`
   has no directed 3-cycles, and every bidirectional pair changes the same block.
5. Exact integer mass `= 361383945728`, certifying `η = (31/32) * mass / 2^40 = 21880668589 / 68719476736`.
-/

namespace Capacity27Record.FlagTable2222

def maskAt (idx : Nat) : Nat :=
  match idx / 25 with
  | 0 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 40
    | 2 => 1
    | 3 => 1
    | 4 => 40
    | 5 => 8
    | 6 => 256
    | 7 => 192
    | 8 => 8
    | 9 => 320
    | 10 => 6
    | 11 => 1
    | 12 => 1
    | 13 => 384
    | 14 => 8
    | 15 => 8
    | 16 => 256
    | 17 => 192
    | 18 => 8
    | 19 => 8
    | 20 => 3
    | 21 => 384
    | 22 => 192
    | 23 => 192
    | 24 => 320
    | _ => 0
  | 1 =>
    match idx % 25 with
    | 0 => 6
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 64
    | 5 => 5
    | 6 => 8
    | 7 => 2560
    | 8 => 1536
    | 9 => 2560
    | 10 => 8
    | 11 => 1
    | 12 => 64
    | 13 => 64
    | 14 => 64
    | 15 => 5
    | 16 => 1
    | 17 => 64
    | 18 => 64
    | 19 => 1024
    | 20 => 64
    | 21 => 64
    | 22 => 3072
    | 23 => 64
    | _ => 0
  | 2 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | 4 => 48
    | 5 => 5
    | 6 => 1
    | 7 => 2560
    | 8 => 1
    | 9 => 8
    | 10 => 8
    | 11 => 64
    | 12 => 64
    | 13 => 64
    | 14 => 2560
    | 15 => 5
    | 16 => 64
    | 17 => 64
    | 18 => 64
    | 19 => 8
    | 20 => 64
    | 21 => 64
    | 22 => 64
    | 23 => 64
    | _ => 0
  | 3 =>
    match idx % 25 with
    | 0 => 3
    | 1 => 16
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 6
    | 6 => 3072
    | 7 => 8
    | 8 => 8
    | 9 => 2560
    | 10 => 8
    | 11 => 64
    | 12 => 1
    | 13 => 1
    | 14 => 64
    | 15 => 6
    | 16 => 64
    | 17 => 1
    | 18 => 1
    | 19 => 1024
    | 20 => 512
    | 21 => 2560
    | 22 => 64
    | 23 => 1536
    | _ => 0
  | 4 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 8
    | 2 => 8
    | 3 => 8
    | 4 => 40
    | 5 => 1536
    | 6 => 1536
    | 7 => 1536
    | 8 => 3072
    | 11 => 1536
    | 12 => 1536
    | 13 => 3072
    | 15 => 3072
    | 16 => 3072
    | 17 => 2560
    | 18 => 2560
    | 20 => 3072
    | _ => 0
  | 5 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 48
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 6
    | 6 => 8
    | 7 => 512
    | 8 => 384
    | 9 => 128
    | 10 => 8
    | 11 => 8
    | 12 => 64
    | 13 => 384
    | 14 => 8
    | 15 => 8
    | 16 => 192
    | 17 => 1
    | 18 => 1
    | 19 => 8
    | 20 => 6
    | 21 => 512
    | 22 => 384
    | 23 => 512
    | _ => 0
  | 6 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 32
    | 3 => 1
    | 4 => 48
    | 5 => 1
    | 6 => 512
    | 7 => 8
    | 8 => 8
    | 10 => 5
    | 11 => 512
    | 12 => 8
    | 13 => 8
    | 15 => 8
    | 16 => 8
    | 18 => 512
    | 20 => 64
    | _ => 0
  | 7 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 1
    | 3 => 32
    | 4 => 64
    | 7 => 512
    | 8 => 8
    | 10 => 3
    | 11 => 512
    | 13 => 8
    | 15 => 8
    | 16 => 1
    | 17 => 512
    | 18 => 1
    | 20 => 1
    | _ => 0
  | 8 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 1
    | 3 => 64
    | 4 => 48
    | 5 => 1
    | 7 => 512
    | 8 => 64
    | 10 => 3
    | 12 => 512
    | 13 => 64
    | 15 => 3
    | 16 => 64
    | 17 => 512
    | 20 => 64
    | _ => 0
  | 9 =>
    match idx % 25 with
    | 0 => 48
    | 5 => 512
    | _ => 0
  | 10 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 24
    | 3 => 1
    | 4 => 24
    | 5 => 8
    | 6 => 192
    | 7 => 8
    | 8 => 256
    | 9 => 8
    | 10 => 8
    | 11 => 192
    | 12 => 8
    | 13 => 256
    | 14 => 8
    | 15 => 5
    | 16 => 1
    | 17 => 192
    | 18 => 1
    | 19 => 128
    | 20 => 5
    | 21 => 192
    | 22 => 512
    | 23 => 512
    | _ => 0
  | 11 =>
    match idx % 25 with
    | 0 => 6
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 4 => 24
    | 5 => 2
    | 6 => 512
    | 8 => 512
    | 10 => 6
    | 11 => 512
    | 13 => 512
    | 15 => 512
    | 16 => 512
    | 17 => 64
    | 18 => 8
    | _ => 0
  | 12 =>
    match idx % 25 with
    | 0 => 6
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 6
    | 6 => 512
    | 7 => 1
    | 8 => 1
    | 10 => 6
    | 11 => 512
    | 12 => 1
    | 13 => 1
    | 15 => 512
    | 16 => 512
    | 17 => 8
    | 18 => 8
    | 20 => 512
    | _ => 0
  | 13 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 1
    | 3 => 64
    | 4 => 24
    | 5 => 2
    | 6 => 8
    | 7 => 512
    | 10 => 3
    | 12 => 512
    | 15 => 6
    | 16 => 8
    | 17 => 8
    | 18 => 64
    | _ => 0
  | 14 =>
    match idx % 25 with
    | 0 => 16
    | 2 => 512
    | 10 => 512
    | _ => 0
  | 15 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 1
    | 3 => 48
    | 4 => 24
    | 5 => 3
    | 6 => 192
    | 7 => 256
    | 8 => 8
    | 9 => 128
    | 10 => 8
    | 11 => 192
    | 12 => 256
    | 13 => 8
    | 14 => 8
    | 15 => 8
    | 16 => 1
    | 17 => 1
    | 18 => 384
    | 19 => 8
    | 20 => 3
    | 21 => 512
    | 22 => 512
    | 23 => 192
    | _ => 0
  | 16 =>
    match idx % 25 with
    | 0 => 6
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 4 => 48
    | 5 => 4
    | 6 => 8
    | 7 => 64
    | 8 => 512
    | 10 => 6
    | 11 => 8
    | 12 => 64
    | 13 => 512
    | 15 => 512
    | 16 => 512
    | 18 => 512
    | _ => 0
  | 17 =>
    match idx % 25 with
    | 0 => 6
    | 1 => 32
    | 2 => 1
    | 3 => 1
    | 4 => 64
    | 5 => 64
    | 6 => 8
    | 7 => 8
    | 8 => 512
    | 10 => 6
    | 11 => 8
    | 12 => 8
    | 15 => 512
    | 16 => 1
    | 17 => 1
    | 18 => 512
    | 20 => 512
    | _ => 0
  | 18 =>
    match idx % 25 with
    | 0 => 3
    | 1 => 1
    | 2 => 32
    | 3 => 1
    | 4 => 48
    | 5 => 4
    | 6 => 64
    | 7 => 8
    | 10 => 5
    | 11 => 64
    | 12 => 8
    | 13 => 8
    | 15 => 8
    | 17 => 512
    | 18 => 8
    | _ => 0
  | 19 =>
    match idx % 25 with
    | 0 => 6
    | 2 => 512
    | 5 => 512
    | 15 => 512
    | _ => 0
  | 20 =>
    match idx % 25 with
    | 0 => 5
    | 1 => 1
    | 2 => 48
    | 3 => 1
    | 4 => 48
    | 5 => 5
    | 6 => 1
    | 7 => 64
    | 8 => 256
    | 10 => 8
    | 15 => 8
    | 20 => 320
    | _ => 0
  | 21 =>
    match idx % 25 with
    | 0 => 6
    | 1 => 64
    | 2 => 1
    | 3 => 64
    | 10 => 2
    | 15 => 2
    | _ => 0
  | 22 =>
    match idx % 25 with
    | 0 => 6
    | 1 => 1
    | 2 => 16
    | 3 => 1
    | _ => 0
  | 23 =>
    match idx % 25 with
    | 0 => 3
    | 1 => 1
    | 3 => 1
    | 10 => 5
    | 15 => 5
    | _ => 0
  | 24 =>
    match idx % 25 with
    | _ => 0
  | _ => 0

def dimOf (d : Nat) : Nat :=
  match d with
  | 0 => 0
  | 4 => 2
  | _ => 1

def getDigit (idx j : Nat) : Nat :=
  match j with
  | 0 => idx % 5
  | 1 => (idx / 5) % 5
  | 2 => (idx / 25) % 5
  | _ => (idx / 125) % 5

def setDigit (idx j val : Nat) : Nat :=
  let d0 := if j == 0 then val else idx % 5
  let d1 := if j == 1 then val else (idx / 5) % 5
  let d2 := if j == 2 then val else (idx / 25) % 5
  let d3 := if j == 3 then val else (idx / 125) % 5
  d0 + 5 * d1 + 25 * d2 + 125 * d3

def profRank (idx : Nat) : Nat :=
  dimOf (idx % 5) + dimOf ((idx / 5) % 5) +
  dimOf ((idx / 25) % 5) + dimOf ((idx / 125) % 5)

def hasBit (m b : Nat) : Bool := (m >>> b) % 2 == 1

/-- Check if `p -> q` is a selected edge where `q` differs from `p` in block `j` with digit `dq`. -/
def edgeSelectedBlk (p j dq : Nat) : Bool :=
  let dp := getDigit p j
  let m := maskAt p
  let start := 3 * j
  if dp == 0 then
    if dq == 1 then hasBit m start
    else if dq == 2 then hasBit m (start + 1)
    else if dq == 3 then hasBit m (start + 2)
    else false
  else if dp != 4 && dq == 4 then
    hasBit m start
  else false

def rises (idx : Nat) : List (Nat × Nat × Nat) :=
  let addBlk (j : Nat) : List (Nat × Nat × Nat) :=
    let d := getDigit idx j
    let start := 3 * j
    if d == 0 then
      [(start, j, setDigit idx j 1), (start + 1, j, setDigit idx j 2), (start + 2, j, setDigit idx j 3)]
    else if d == 4 then []
    else [(start, j, setDigit idx j 4)]
  addBlk 0 ++ addBlk 1 ++ addBlk 2 ++ addBlk 3

def freeAfter (idx j : Nat) : Nat :=
  let f1 := if j < 1 then 2 - dimOf ((idx / 5) % 5) else 0
  let f2 := if j < 2 then 2 - dimOf ((idx / 25) % 5) else 0
  let f3 := if j < 3 then 2 - dimOf ((idx / 125) % 5) else 0
  f1 + f2 + f3

def shearOf (idx : Nat) : Nat :=
  dimOf (idx % 5) * freeAfter idx 0 +
  dimOf ((idx / 5) % 5) * freeAfter idx 1 +
  dimOf ((idx / 25) % 5) * freeAfter idx 2

def glProd (r : Nat) : Nat :=
  match r with
  | 0 => 1
  | 1 => 15
  | 2 => 210
  | 3 => 2520
  | 4 => 20160
  | _ => 0

def edgeWeight (idx j : Nat) : Nat :=
  let r := profRank idx
  (1 <<< (shearOf idx + r + freeAfter idx j)) * glProd r

def checkForwardAndMass : Bool :=
  let rec go (idx edges mass : Nat) : Bool :=
    if idx >= 625 then
      edges == 477 && mass == 361383945728
    else
      let m := maskAt idx
      let r := profRank idx
      let rs := rises idx
      let chosen := rs.filter fun (bit, _, _) => hasBit m bit
      let usedMask := chosen.foldl (fun acc (bit, _, _) => acc ||| (1 <<< bit)) 0
      if usedMask != m then false
      else if chosen.length > 2 then false
      else if chosen.length > 0 && r > 4 then false
      else
        let sameBlk :=
          match chosen with
          | [] => true
          | [_] => true
          | (_, j1, _) :: (_, j2, _) :: _ => j1 == j2
        if !sameBlk then false
        else
          let addMass := chosen.foldl (fun acc (_, j, _) => acc + edgeWeight idx j) 0
          go (idx + 1) (edges + chosen.length) (mass + addMass)
  go 0 0 0

def incomingCountBlk (q j : Nat) : Nat :=
  let d := getDigit q j
  if d == 0 then 0
  else if d == 4 then
    (if edgeSelectedBlk (setDigit q j 1) j 4 then 1 else 0) +
    (if edgeSelectedBlk (setDigit q j 2) j 4 then 1 else 0) +
    (if edgeSelectedBlk (setDigit q j 3) j 4 then 1 else 0)
  else
    if edgeSelectedBlk (setDigit q j 0) j d then 1 else 0

def checkReverse : Bool :=
  let rec go (q : Nat) : Bool :=
    if q >= 625 then true
    else
      let c0 := incomingCountBlk q 0
      let c1 := incomingCountBlk q 1
      let c2 := incomingCountBlk q 2
      let c3 := incomingCountBlk q 3
      let active := (if c0 > 0 then 1 else 0) + (if c1 > 0 then 1 else 0) +
                    (if c2 > 0 then 1 else 0) + (if c3 > 0 then 1 else 0)
      let ok := active <= 1 && c0 <= 2 && c1 <= 2 && c2 <= 2 && c3 <= 2
      if ok then go (q + 1) else false
  go 0

def checkCyclesForBase (p : Nat) : Bool :=
  let rs := (rises p).map (fun (_, j, x) => (j, x))
  let hasArc (a b : Nat × Nat) : Bool :=
    a.2 != b.2 &&
    (if a.1 == b.1 then edgeSelectedBlk a.2 b.1 4
     else edgeSelectedBlk a.2 b.1 (getDigit b.2 b.1))
  rs.all fun a =>
    rs.all fun b =>
      if !hasArc a b then true
      else
        let biOk := if hasArc b a then a.1 == b.1 else true
        let triOk := rs.all fun c => !(hasArc b c && hasArc c a)
        biOk && triOk

def checkAllCycles : Bool :=
  let rec go (p : Nat) : Bool :=
    if p >= 625 then true
    else if profRank p <= 3 then
      if checkCyclesForBase p then go (p + 1) else false
    else go (p + 1)
  go 0

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem forward_and_mass_ok : checkForwardAndMass = true := by decide +kernel

theorem reverse_ok : checkReverse = true := by decide +kernel

theorem cycles_ok : checkAllCycles = true := by decide +kernel

theorem eta_exact_identity :
    31 * 361383945728 * 68719476736 = 21880668589 * (32 * 2 ^ 40) ∧
    21880668589 * 10 ^ 10 > 3184056344 * 68719476736 := by decide

end Capacity27Record.FlagTable2222
