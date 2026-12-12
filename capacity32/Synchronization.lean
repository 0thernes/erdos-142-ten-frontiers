module

@[expose] public section

/-!
# Synchronization of the 32-step ternary cap-set gadget

A row is an eight-bit natural number. Bits 0 and 1 encode the source
and the complement of the destination. Bits 2 through 7 are real.
The row alphabet is gadget A in Jack Linge's certs/c3.json.
Only the finite synchronization implication is proved here.
-/
namespace Cap4a

def alphabet : List Nat :=
  [209, 57, 85, 177, 29, 109, 205, 229, 233, 173, 99, 139, 39, 120, 75, 135, 180, 216, 116, 236, 226, 18, 156, 198, 170, 46, 78]

def src (r : Nat) := r % 2
def dst (r : Nat) := 1 - (r / 2) % 2
def bit (r i : Nat) := (r / 2^i) % 2
def marks (r : Nat) := bit r 2 + bit r 3 + bit r 5 + bit r 6 + bit r 7
def kind (r : Nat) := 1000 * src r + 100 * dst r + 10 * marks r + (1 - bit r 4)
def zeros (r : Nat) := 1 - src r
def score (first : Bool) (r : Nat) : Nat :=
  match kind r with
  | 0 => 1
  | 31 => if first then 3 else 2
  | 130 => if first then 5 else 3
  | 1021 => 0
  | 1120 => if first then 2 else 1
  | _ => 0 -- 1141 or blocker 236 (0151)

structure Triple where
  x : Nat
  y : Nat
  z : Nat

def total (f : Nat → Nat) (t : Triple) := f t.x + f t.y + f t.z

/-- Any occurrence of exactly two ones has either a differing x,y and a
one in z, or a differing y,z and a one in x. Mask 252 keeps bits 2..7. -/
def conflicts (t : Triple) :=
  (((t.x ^^^ t.y) &&& t.z) ||| ((t.y ^^^ t.z) &&& t.x)) &&& 252

def good (t : Triple) : Prop :=
  t.x ∈ alphabet ∧ t.y ∈ alphabet ∧ t.z ∈ alphabet ∧ conflicts t = 0

def same (t : Triple) := t.x = t.y ∧ t.y = t.z
def unblocked (t : Triple) := t.x ≠ 236 ∧ t.y ≠ 236 ∧ t.z ≠ 236

def laws (t : Triple) : Prop :=
  (total src t = 1 → total dst t = 1 ∧ unblocked t ∧ total zeros t = 2) ∧
  (total dst t = 2 → total src t = 2 ∧ unblocked t ∧
     total (score true) t ≤ 5 ∧ total (score false) t ≤ 3) ∧
  (total src t ≠ 2 → total dst t ≠ 1 → same t)

instance (t : Triple) : Decidable (laws t) := by
  unfold laws unblocked same
  infer_instance

def test (x y z : Nat) : Bool :=
  let t : Triple := ⟨x,y,z⟩
  if conflicts t = 0 then decide (laws t) else true

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

theorem rowTable :
    (alphabet.all fun x => alphabet.all fun y => alphabet.all (test x y)) = true := by
  decide +kernel

theorem localLaws (t : Triple) (h : good t) : laws t := by
  obtain ⟨hx,hy,hz,hc⟩ := h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp rowTable t.x hx) t.y hy) t.z hz
  unfold test at ht
  dsimp only at ht
  rw [ite_eq_left hc] at ht
  exact of_decide_eq_true ht

/-- Only the sum of the three port bits has to match at each boundary.
This is weaker than requiring the three walks to match separately. -/
def chain (b : Nat) : List Triple → Nat → Prop
  | [], a => a = b
  | t :: ts, a => good t ∧ total src t = a ∧ chain b ts (total dst t)

def zeroCount (p : Triple → Nat) : List Triple → Nat
  | [] => 0
  | t :: ts => zeros (p t) + zeroCount p ts

def lower (p : Triple → Nat) : List Triple → Bool → Nat
  | [], _ => 0
  | t :: ts, first => score first (p t) + lower p ts false

def accepted (p : Triple → Nat) (ts : List Triple) : Prop :=
  (∃ t ∈ ts, p t = 236) ∨ (zeroCount p ts ≤ 21 ∧ 33 ≤ lower p ts true)

def free (ts : List Triple) := ∀ t ∈ ts, unblocked t

theorem consFree {t : Triple} {ts : List Triple} (h : unblocked t)
    (hs : free ts) : free (t :: ts) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h
  · exact hs u hu

theorem ones {ts : List Triple} {a b : Nat} (h : chain b ts a) (ha : a = 1) :
    b = 1 ∧ free ts ∧
    zeroCount Triple.x ts + zeroCount Triple.y ts + zeroCount Triple.z ts = 2 * ts.length := by
  induction ts generalizing a with
  | nil =>
    change a = b at h
    exact ⟨h.symm.trans ha, (by intro t ht; cases ht), rfl⟩
  | cons t ts ih =>
    obtain ⟨hg, hs, ht⟩ := h
    obtain ⟨hd, hu, hz⟩ := (localLaws t hg).1 (hs.trans ha)
    obtain ⟨hb, hf, he⟩ := ih ht hd
    refine ⟨hb, consFree hu hf, ?_⟩
    simp only [zeroCount, List.length_cons]
    unfold total at hz
    omega

theorem twos {ts : List Triple} {a : Nat} (h : chain 2 ts a) (first : Bool) :
    a = 2 ∧ free ts ∧
    lower Triple.x ts first + lower Triple.y ts first + lower Triple.z ts first ≤
      3 * ts.length + (if first then 2 else 0) := by
  induction ts generalizing a first with
  | nil =>
    change a = 2 at h
    refine ⟨h, (by intro t ht; cases ht), ?_⟩
    simp [lower]
  | cons t ts ih =>
    obtain ⟨hg, hs, ht⟩ := h
    obtain ⟨hd, hf, he⟩ := ih ht false
    obtain ⟨ha, hu, h5, h3⟩ := (localLaws t hg).2.1 hd
    refine ⟨hs.symm.trans ha, consFree hu hf, ?_⟩
    unfold total at h5 h3
    cases first <;> simp only [lower, List.length_cons, Bool.false_eq_true,
      ite_false, ite_true] at * <;> omega

theorem other {ts : List Triple} {a b : Nat} (h : chain b ts a)
    (ha : a ≠ 2) (hb : b ≠ 1) : ∀ t ∈ ts, same t := by
  induction ts generalizing a with
  | nil => intro t ht; cases ht
  | cons t ts ih =>
    obtain ⟨hg, hs, ht⟩ := h
    have hs2 : total src t ≠ 2 := fun e => ha (hs.symm.trans e)
    have hd1 : total dst t ≠ 1 := fun e => hb (ones ht e).1
    have hd2 : total dst t ≠ 2 := fun e => hs2 ((localLaws t hg).2.1 e).1
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact (localLaws _ hg).2.2 hs2 hd1
    · exact ih ht hd2 u hu

theorem thresholds {ts : List Triple} (hf : free ts)
    (hx : accepted Triple.x ts) (hy : accepted Triple.y ts) (hz : accepted Triple.z ts) :
    zeroCount Triple.x ts + zeroCount Triple.y ts + zeroCount Triple.z ts ≤ 63 ∧
    99 ≤ lower Triple.x ts true + lower Triple.y ts true + lower Triple.z ts true := by
  rcases hx with ⟨t, ht, eq⟩ | ⟨hx1, hx2⟩
  · exact False.elim ((hf t ht).1 eq)
  rcases hy with ⟨t, ht, eq⟩ | ⟨hy1, hy2⟩
  · exact False.elim ((hf t ht).2.1 eq)
  rcases hz with ⟨t, ht, eq⟩ | ⟨hz1, hz2⟩
  · exact False.elim ((hf t ht).2.2 eq)
  omega

/-- A compatible closed triple of length 32 whose projections meet the
filters must consist of three identical row sequences. -/
theorem synchronization {ts : List Triple} {a : Nat}
    (len : ts.length = 32) (closed : chain a ts a)
    (hx : accepted Triple.x ts) (hy : accepted Triple.y ts) (hz : accepted Triple.z ts) :
    ∀ t ∈ ts, same t := by
  by_cases ha : a = 1
  · obtain ⟨_, hf, he⟩ := ones closed ha
    have h63 := (thresholds hf hx hy hz).1
    omega
  by_cases hb : a = 2
  · subst a
    obtain ⟨_, hf, he⟩ := twos closed true
    have h99 := (thresholds hf hx hy hz).2
    simp only [ite_true] at he
    omega
  exact other closed hb ha

#print axioms synchronization
end Cap4a
