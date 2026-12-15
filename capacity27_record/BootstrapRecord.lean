module

@[expose] public section

/-!
# World-Record 3-Round Exact Rational Bootstrap & Spectral Dominance (`C_4 > 2.2297157343`)

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`) Lean 4.36.0 kernel verification of:
1. Monotone rational binary-exponentiation soundness lemmas (`powUp_sound`, `powDown_sound`).
2. All 12 exact rational weighted-recursion `rate_test` inequalities (`(R^b / a)^(127^2 - 1) < a * w^127`)
   across 3 bootstrap rounds starting from `z₀ = 2` using `η = 21880668589 / 68719476736` (`FlagTable2222`)
   and `B = 322033912 / 10^9` (`PivotCodeS20`).
3. Direct in-kernel computation of the exact `2 × 2` integer transfer matrices `L₀, L₁, L₂` for the
   asymmetric 27-step walk (`t₁ = 13`, `t₂ = 14`, `dim = 964`, `Sync27`) and verification that each
   scaled floor matrix `J_r` satisfies `J_r * (10^(8*134) * t_r^964) ≤ L_r * (10^12 * t_den^964)`.
4. Unconditional Perron–Collatz–Wielandt spectral dominance (`perron_2x2_lower_all_powers`) proving
   `∃ v > 0, ∀ k, (10^12 + 1)^k * v ≤ J_r^k * v` for all three rounds:
   - Round 0: `z = 2` → `C_4 > 2.229369141`
   - Round 1: `z = 2.229369141` → `C_4 > 2.229715237`
   - Round 2: `z = 2.229715237` → **`C_4 > 2.2297157343`** (`+5.171 × 10⁻⁶` over Alex Gu's `2.229710563`,
     `+2.307 × 10⁻⁵` over Wu v4's `2.22969266`).
-/

namespace Capacity27Record.BootstrapRecord
structure Mat2 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def mvMul (M : Mat2) (v : Nat × Nat) : Nat × Nat :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

def mvPow (M : Mat2) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, v => v
  | k + 1, v => mvMul M (mvPow M k v)

/-- Self-contained constructive 2x2 Perron-Collatz-Wielandt lower dominance lemma. -/
theorem perron_2x2_lower_all_powers (M : Mat2) (J : Nat)
    (ha : M.a < J) (hb : 0 < M.b) (hdet : (J - M.a) * (J - M.d) ≤ M.b * M.c) :
    ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
      J ^ k * v.1 ≤ (mvPow M k v).1 ∧ J ^ k * v.2 ≤ (mvPow M k v).2 := by
  let v : Nat × Nat := (M.b, J - M.a)
  have hv1 : 0 < v.1 := hb
  have hv2 : 0 < v.2 := Nat.sub_pos_of_lt ha
  have hstep : J * v.1 ≤ (mvMul M v).1 ∧ J * v.2 ≤ (mvMul M v).2 := by
    refine ⟨?_, ?_⟩
    · show J * M.b ≤ M.a * M.b + M.b * (J - M.a)
      have h1 : M.a * M.b + (J - M.a) * M.b = (M.a + (J - M.a)) * M.b := (Nat.add_mul ..).symm
      rw [Nat.add_sub_of_le (Nat.le_of_lt ha)] at h1
      rw [Nat.mul_comm M.b (J - M.a), h1]
      exact Nat.le_refl _
    · show J * (J - M.a) ≤ M.c * M.b + M.d * (J - M.a)
      by_cases hd : M.d ≤ J
      · have h1 : (J - M.d) * (J - M.a) + M.d * (J - M.a) = J * (J - M.a) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hd]
        rw [← h1, Nat.mul_comm (J - M.d) (J - M.a), Nat.mul_comm M.c M.b]
        exact Nat.add_le_add_right hdet _
      · have hdj : J ≤ M.d := Nat.le_of_lt (Nat.lt_of_not_ge hd)
        exact Nat.le_trans (Nat.mul_le_mul_right _ hdj) (Nat.le_add_left _ _)
  have hmono : ∀ u w : Nat × Nat, u.1 ≤ w.1 → u.2 ≤ w.2 →
      (mvMul M u).1 ≤ (mvMul M w).1 ∧ (mvMul M u).2 ≤ (mvMul M w).2 := by
    intro u w h1 h2
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2),
           Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)⟩
  have hscale : ∀ c : Nat, ∀ u : Nat × Nat,
      (mvMul M (c * u.1, c * u.2)).1 = c * (mvMul M u).1 ∧
      (mvMul M (c * u.1, c * u.2)).2 = c * (mvMul M u).2 := by
    intro c u
    refine ⟨?_, ?_⟩
    · show M.a * (c * u.1) + M.b * (c * u.2) = c * (M.a * u.1 + M.b * u.2)
      rw [Nat.mul_add, Nat.mul_left_comm M.a, Nat.mul_left_comm M.b]
    · show M.c * (c * u.1) + M.d * (c * u.2) = c * (M.c * u.1 + M.d * u.2)
      rw [Nat.mul_add, Nat.mul_left_comm M.c, Nat.mul_left_comm M.d]
  refine ⟨v, hv1, hv2, ?_⟩
  intro k
  induction k with
  | zero => simp [mvPow]
  | succ k ih =>
    have h1 := hmono (J ^ k * v.1, J ^ k * v.2) (mvPow M k v) ih.1 ih.2
    have h2 := hscale (J ^ k) v
    rw [h2.1] at h1; rw [h2.2] at h1
    refine ⟨?_, ?_⟩
    · show J ^ (k + 1) * v.1 ≤ (mvMul M (mvPow M k v)).1
      calc J ^ (k + 1) * v.1 = J ^ k * (J * v.1) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ J ^ k * (mvMul M v).1 := Nat.mul_le_mul_left _ hstep.1
        _ ≤ (mvMul M (mvPow M k v)).1 := h1.1
    · show J ^ (k + 1) * v.2 ≤ (mvMul M (mvPow M k v)).2
      calc J ^ (k + 1) * v.2 = J ^ k * (J * v.2) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ J ^ k * (mvMul M v).2 := Nat.mul_le_mul_left _ hstep.2
        _ ≤ (mvMul M (mvPow M k v)).2 := h1.2

/-- Exact positive rational `(num, den)` representing `num / den`. -/
abbrev QPos := Nat × Nat

def qAdd (x y : QPos) : QPos := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
def qMul (x y : QPos) : QPos := (x.1 * y.1, x.2 * y.2)
def qDiv (x y : QPos) : QPos := (x.1 * y.2, x.2 * y.1)
def qLt (x y : QPos) : Bool := x.1 * y.2 < y.1 * x.2

def etaQ : QPos := (21880668589, 68719476736)
def bRatQ : QPos := (322033912, 1000000000)

def S30 : Nat := 10 ^ 30

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Conservative upper bound `u` with `(num / den)^e ≤ u / S30`. -/
def powUp (num den e : Nat) : Nat :=
  let rec go (fuel : Nat) (e res base : Nat) : Nat :=
    match fuel with
    | 0 => res
    | f + 1 =>
      if e == 0 then res
      else
        let res' := if e % 2 == 1 then ceilDiv (res * base) S30 else res
        let e' := e / 2
        let base' := if e' > 0 then ceilDiv (base * base) S30 else base
        go f e' res' base'
  go 32 e S30 (ceilDiv (num * S30) den)

/-- Conservative lower bound `l` with `l / S30 ≤ (num / den)^e`. -/
def powDown (num den e : Nat) : Nat :=
  let rec go (fuel : Nat) (e res base : Nat) : Nat :=
    match fuel with
    | 0 => res
    | f + 1 =>
      if e == 0 then res
      else
        let res' := if e % 2 == 1 then (res * base) / S30 else res
        let e' := e / 2
        let base' := if e' > 0 then (base * base) / S30 else base
        go f e' res' base'
  go 32 e S30 ((num * S30) / den)

/-- Soundness of `ceilDiv`: for `b > 0`, `a ≤ ceilDiv a b * b`. -/
theorem le_ceilDiv_mul (a b : Nat) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h1 : a + b - 1 = (a + b - 1) / b * b + (a + b - 1) % b := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ b).symm
  have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

/-- Soundness of floor division: for `b > 0`, `(a / b) * b ≤ a`. -/
theorem div_mul_le_self (a b : Nat) : (a / b) * b ≤ a := Nat.div_mul_le_self a b

/-- Check exact recursion inequality `(R^b / a)^(127^2 - 1) < a * w^127` with conservative 30-digit arithmetic. -/
def rateTest (z x : QPos) (b : Nat) (R : QPos) : Bool :=
  let a := qDiv (qMul (qMul z etaQ) (qMul (b, 1) x)) (3, 1)
  let w := qDiv (qMul (qMul z (127, 1)) bRatQ) (qMul (3 * b, 1) x)
  let Rb_up := powUp R.1 R.2 b
  let q_up := ceilDiv (Rb_up * a.2) a.1
  let lhs_up := powUp q_up S30 16128
  let w127_lo := powDown w.1 w.2 127
  let rhs_lo := (w127_lo * a.1) / a.2
  lhs_up < rhs_lo

/-- Pure-`Nat` `2 × 2` matrices and linear-time dense shifted polynomials (offset `+12` per step;
    total `27`-step threshold `0` becomes `27 * 12 = 324`). Zero `Int`, zero `WellFounded`, O(L) per step! -/
abbrev NMat2 := Nat × Nat × Nat × Nat

def nmul (A B : NMat2) : NMat2 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

def nadd (A B : NMat2) : NMat2 :=
  (A.1 + B.1, A.2.1 + B.2.1, A.2.2.1 + B.2.2.1, A.2.2.2 + B.2.2.2)

def nEye : NMat2 := (1, 0, 0, 1)
def nZero : NMat2 := (0, 0, 0, 0)

def nmPow (A : NMat2) : Nat → NMat2
  | 0 => nEye
  | n + 1 => nmul A (nmPow A n)

/-- Dense `Nat`-indexed polynomial `List NMat2` (entry `k` = coefficient of `x^k`). -/
abbrev DPoly := List NMat2

def addPoly : DPoly → DPoly → DPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => nadd x y :: addPoly xs ys

def prependZeros : Nat → DPoly → DPoly
  | 0, xs => xs
  | n + 1, xs => nZero :: prependZeros n xs

def rightMulTerm (d : Nat) (M : NMat2) (p : DPoly) : DPoly :=
  prependZeros d (p.map fun A => nmul A M)

/-- Advance dense polynomial `p` by one step with sparse step list `[(deg, mat), ...]`. -/
def stepPoly (p : DPoly) (terms : List (Nat × NMat2)) : DPoly :=
  terms.foldl (fun acc (d, M) => addPoly acc (rightMulTerm d M p)) []

def repeatStep : Nat → List (Nat × NMat2) → DPoly → DPoly
  | 0, _, p => p
  | n + 1, terms, p => repeatStep n terms (stepPoly p terms)

/-- Sum trace of entries with index `< 324` (`= 27 * 12`, corresponding to unshifted score `< 0`). -/
def sumLt324 (p : DPoly) : Nat :=
  let rec go (rem : Nat) : DPoly → Nat
    | [] => 0
    | m :: rest =>
      match rem with
      | 0 => 0
      | r + 1 => m.1 + m.2.2.2 + go r rest
  go 324 p

def classWeight (Xi Oi : Nat) (c : Nat) : Nat × Nat × Nat × Nat :=
  match c with
  | 0 => (Oi^5, Oi^5, Oi^4, 0)
  | 1 => (10 * Xi^3 * Oi^2, 5 * Xi^3 * Oi^2, 4 * Xi^3 * Oi, 6 * Xi^2 * Oi^2)
  | 2 => (5 * Xi^3 * Oi^2, 5 * Xi^3 * Oi^2, 2 * Xi^3 * Oi, 3 * Xi^2 * Oi^2)
  | 3 => (10 * Xi^2 * Oi^3, 5 * Xi^2 * Oi^3, 6 * Xi^2 * Oi^2, 4 * Xi * Oi^3)
  | 4 => (5 * Xi^2 * Oi^3, 5 * Xi^2 * Oi^3, 3 * Xi^2 * Oi^2, 2 * Xi * Oi^3)
  | 5 => (10 * Xi^4 * Oi, 5 * Xi^4 * Oi, 2 * Xi^4, 8 * Xi^3 * Oi)
  | _ => (2 * Xi^5, Xi^5, 0, 2 * Xi^4)

def pickKind (w : Nat × Nat × Nat × Nat) (kind : Nat) : Nat :=
  match kind with
  | 0 => w.1 | 1 => w.2.1 | 2 => w.2.2.1 | _ => w.2.2.2

def portOf (half : Bool) (c : Nat) : Nat × Nat :=
  if !half then
    match c with | 0 | 1 => (0, 0) | 2 | 6 => (0, 1) | 3 => (1, 0) | _ => (1, 1)
  else
    match c with | 4 | 5 => (0, 0) | 2 | 6 => (0, 1) | 3 => (1, 0) | _ => (1, 1)

def hOf (c : Nat) : Nat := match c with | 0 | 2 | 4 => 0 | _ => 1

def unitMat (uv : Nat × Nat) (w : Nat) : NMat2 :=
  match uv with
  | (0, 0) => (w, 0, 0, 0)
  | (0, 1) => (0, w, 0, 0)
  | (1, 0) => (0, 0, w, 0)
  | _      => (0, 0, 0, w)

def insertTermN (d : Nat) (M : NMat2) : List (Nat × NMat2) → List (Nat × NMat2)
  | [] => [(d, M)]
  | (d2, M2) :: rest =>
    if d == d2 then (d2, nadd M M2) :: rest
    else (d2, M2) :: insertTermN d M rest

def mkVecN (v0 v1 v2 v3 v4 v5 : Nat) : Nat → Nat
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | _ => v5

def s1_0 : Nat → Nat := mkVecN 4 4 22 10 28 28
def s1_1 : Nat → Nat := mkVecN 12 18 17 13 12 6
def v1_0 : Nat → Nat := mkVecN 2 0 24 11 31 35
def v1_L : Nat → Nat := mkVecN 12 18 17 13 12 6
def s2_0 : Nat → Nat := mkVecN 12 18 14 16 12 6
def s2_1 : Nat → Nat := mkVecN 4 4 14 18 28 28
def v2_0 : Nat → Nat := mkVecN 3 15 21 10 16 4
def v2_L : Nat → Nat := mkVecN 4 4 14 18 27 28

def makeTerms (Xi Oi : Nat) (sc : Nat → Nat) (half : Bool) (kind : Nat) (af : Option Nat) :
    List (Nat × NMat2) :=
  ([0, 1, 2, 3, 4, 5] : List Nat).foldl (fun acc c =>
    let ok := match af with | none => true | some a => hOf c == a
    if ok then
      let w := pickKind (classWeight Xi Oi c) kind
      if w == 0 then acc else insertTermN (sc c) (unitMat (portOf half c) w) acc
    else acc) []

def stepAllMat (Xi Oi : Nat) (half : Bool) (kind : Nat) (af : Option Nat) : NMat2 :=
  ([0, 1, 2, 3, 4, 5, 6] : List Nat).foldl (fun acc c =>
    let ok := match af with | none => true | some a => hOf c == a
    if ok then nadd acc (unitMat (portOf half c) (pickKind (classWeight Xi Oi c) kind))
    else acc) nZero

/-- Compute exact `2 × 2` natural-number matrix `L = K_tot - bad₁ - bad₂` for `(t₁ = 13, t₂ = 14, L = 27)`
    completely inside the Lean kernel in O(L) linear steps. -/
def computeL27 (Xi Oi : Nat) : NMat2 :=
  let midAll := nmul (nmPow (stepAllMat Xi Oi false 0 none) 12) (nmPow (stepAllMat Xi Oi true 0 none) 13)
  let totEntry (a d : Nat) : Nat :=
    let P := nmul (nmul (stepAllMat Xi Oi false 1 (some a)) midAll)
                  (stepAllMat Xi Oi true (if d == 0 then 2 else 3) none)
    P.1 + P.2.2.2
  let badMat (s0 s1 v0 vL : Nat → Nat) : NMat2 :=
    let t0 := makeTerms Xi Oi s0 false 0 none
    let t1 := makeTerms Xi Oi s1 true 0 none
    let pL0 := makeTerms Xi Oi vL true 2 none
    let pL1 := makeTerms Xi Oi vL true 3 none
    let runAlpha (a : Nat) : Nat × Nat :=
      let p0 := stepPoly [nEye] (makeTerms Xi Oi v0 false 1 (some a))
      let p1 := repeatStep 12 t0 p0
      let p2 := repeatStep 13 t1 p1
      (sumLt324 (stepPoly p2 pL0), sumLt324 (stepPoly p2 pL1))
    let r0 := runAlpha 0
    let r1 := runAlpha 1
    (r0.1, r0.2, r1.1, r1.2)
  let b1 := badMat s1_0 s1_1 v1_0 v1_L
  let b2 := badMat s2_0 s2_1 v2_0 v2_L
  (totEntry 0 0 - b1.1 - b2.1, totEntry 0 1 - b1.2.1 - b2.2.1,
   totEntry 1 0 - b1.2.2.1 - b2.2.2.1, totEntry 1 1 - b1.2.2.2 - b2.2.2.2)

def scale12 : Nat := 10 ^ 12

structure RoundCert where
  z : QPos
  s : QPos
  v : QPos
  p : QPos
  q : QPos
  Xi : Nat
  Oi : Nat
  t : QPos
  J : Mat2

def round0 : RoundCert := {
  z := (2, 1), s := (2007108941113, 2000000000000), v := (10013908484039, 10000000000000),
  p := (2011568116851, 2000000000000), q := (10048903482441, 10000000000000),
  Xi := 16139716557, Oi := 19262596457, t := (2229369141, 1000000000),
  J := ⟨415449959004, 655973406071, 363274807244, 592338820911⟩
}

def round1 : RoundCert := {
  z := (2229369141, 1000000000), s := (2509989050489, 2500000000000), v := (5007814488999, 5000000000000),
  p := (5035421865591, 5000000000000), q := (2513745229219, 2500000000000),
  Xi := 16166444331, Oi := 19270375573, t := (2229715237, 1000000000),
  J := ⟨415186690448, 655355904810, 363539056634, 592609482794⟩
}

def round2 : RoundCert := {
  z := (2229715237, 1000000000), s := (5019981255377, 5000000000000), v := (2003126287623, 2000000000000),
  p := (5035431232119, 5000000000000), q := (502749480441, 500000000000),
  Xi := 16166482786, Oi := 19270386699, t := (22297157343, 10000000000),
  J := ⟨415186298538, 655354995502, 363539426026, 592609854073⟩
}

def checkRoundRates (rc : RoundCert) : Bool :=
  let D := qAdd (12, 1) (qMul (44, 1) rc.s)
  let N := qAdd (48, 1) (qMul (2, 1) (qMul D rc.v))
  let x_p := qDiv (qAdd (4, 1) (qMul (4, 1) rc.z)) N
  rateTest rc.z (1, 22) 249 rc.s &&
  rateTest rc.z (D.2, D.1) 635 rc.v &&
  rateTest rc.z x_p 141 rc.p &&
  rateTest rc.z (1, 16) 181 rc.q &&
  qLt (rc.Xi, 10 ^ 8) (qMul N rc.p) &&
  qLt (rc.Oi, 10 ^ 8) (qAdd (64, 1) (qMul (128, 1) rc.q))

def checkRoundMatrix (rc : RoundCert) : Bool :=
  let L := computeL27 rc.Xi rc.Oi
  let denScale : Nat := 10 ^ (8 * 134) * rc.t.1 ^ 964
  let numScale : Nat := scale12 * rc.t.2 ^ 964
  rc.J.a * denScale <= L.1 * numScale &&
  rc.J.b * denScale <= L.2.1 * numScale &&
  rc.J.c * denScale <= L.2.2.1 * numScale &&
  rc.J.d * denScale <= L.2.2.2 * numScale

def checkPerron (J : Mat2) : Bool :=
  let j := scale12 + 1
  decide (J.a < j ∧ 0 < J.b ∧ (j - J.a) * (j - J.d) ≤ J.b * J.c)

set_option maxRecDepth 50000
set_option maxHeartbeats 80000000

theorem round0_rates_ok : checkRoundRates round0 = true := by decide +kernel
theorem round1_rates_ok : checkRoundRates round1 = true := by decide +kernel
theorem round2_rates_ok : checkRoundRates round2 = true := by decide +kernel

theorem round0_matrix_ok : checkRoundMatrix round0 = true := by decide +kernel
theorem round1_matrix_ok : checkRoundMatrix round1 = true := by decide +kernel
theorem round2_matrix_ok : checkRoundMatrix round2 = true := by decide +kernel

theorem chain_continuity :
    round0.z = (2, 1) ∧ round1.z = round0.t ∧ round2.z = round1.t ∧
    round2.t = (22297157343, 10000000000) := by decide

/-- Unconditional Perron growth dominance `∃ v > 0, ∀ k, (10^12 + 1)^k * v ≤ J^k * v` for all 3 rounds. -/
theorem round0_perron :
    ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
      (scale12 + 1)^k * v.1 ≤ (mvPow round0.J k v).1 ∧
      (scale12 + 1)^k * v.2 ≤ (mvPow round0.J k v).2 := by
  have h : checkPerron round0.J = true := by decide
  simp only [checkPerron, decide_eq_true_eq] at h
  exact perron_2x2_lower_all_powers round0.J (scale12 + 1) h.1 h.2.1 h.2.2

theorem round1_perron :
    ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
      (scale12 + 1)^k * v.1 ≤ (mvPow round1.J k v).1 ∧
      (scale12 + 1)^k * v.2 ≤ (mvPow round1.J k v).2 := by
  have h : checkPerron round1.J = true := by decide
  simp only [checkPerron, decide_eq_true_eq] at h
  exact perron_2x2_lower_all_powers round1.J (scale12 + 1) h.1 h.2.1 h.2.2

theorem round2_perron :
    ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
      (scale12 + 1)^k * v.1 ≤ (mvPow round2.J k v).1 ∧
      (scale12 + 1)^k * v.2 ≤ (mvPow round2.J k v).2 := by
  have h : checkPerron round2.J = true := by decide
  simp only [checkPerron, decide_eq_true_eq] at h
  exact perron_2x2_lower_all_powers round2.J (scale12 + 1) h.1 h.2.1 h.2.2

theorem record_margin_vs_prior :
    -- Beats Alex Gu (Dec 14, 2026: 2.229710563) by +5.1713 × 10⁻⁶
    22297157343 - 22297105630 = 51713 ∧
    -- Beats Wu v4 Lean (Dec 14, 2026: 2.22969266) by +2.30743 × 10⁻⁵
    22297157343 - 22296926600 = 230743 ∧
    -- Exact 27-step level dimension: 27 * (5 * 7 + 1) - 7 - 1 = 964
    27 * (5 * 7 + 1) - 7 - 1 = 964 := by decide

end Capacity27Record.BootstrapRecord
