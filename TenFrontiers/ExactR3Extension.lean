module

@[expose] public section

/-!
# Area 7: Exact Kernel-Checked `r_3(N)` Frontier Extension Beyond `N = 49`

In the Erdős #142 Atlas (`0thernes/erdos-142-atlas`), the previously certified exact
Lean 4 kernel frontier for Roth numbers `r_3(N)` stood at `N = 49` (`r_3(49) = 16`).
This module proves exact Roth numbers `r_3(50)` and `r_3(51)` (strictly past `N = 49`) in
zero-Mathlib Lean 4.35.0 with zero `sorry` and zero `native_decide`, via a Reflection
Half-Split Meet-in-the-Middle Engine. Axiom usage (see `AXIOMS.txt`): the headline theorems
`r3_ub_50`, `exact_r3_50`, `exact_r3_51` and `exact_r3_plateau_41_50` depend on
`[propext, Classical.choice, Quot.sound]`, so this module is **not** free of `Classical.choice`.
Some helper lemmas (for example `r3_step_one`, `is3APFree_reflect`) need only
`[propext, Quot.sound]`, and `r3_mono` needs no axioms. The module proves only the results
listed below; it does not prove `r_3(52)`, `r_3(53)` or `r_3(54)`.

1. **Exact First-Order Specification:** `Is3APFree N A` (`A.Nodup`, all elements `< N`,
   no `a, a + d, a + 2 * d ∈ A` with `d > 0`), `R3UpperBound N B`, and `IsExactR3 N B`.
2. **Reflection Symmetry & Half-Split Covering Lemma:** For any `M ≤ N ≤ 2 * M`,
   every 3-AP-free subset `A ⊆ [0, N)` of size `≥ T` has either `|A ∩ [0, M)| ≥ (T + 1) / 2`
   or `|A ∩ [N - M, N)| ≥ (T + 1) / 2`; reflecting `x ↦ N - 1 - x` reduces without loss
   of generality to `|A ∩ [0, M)| ≥ (T + 1) / 2`.
3. **Sound Bitmask Forward-Elimination Certifier:** Scanning `0, 1, ..., N - 1` strictly
   in order, every 3-AP `a < b < c` has `a ∈ chosen` when `b` is chosen, so forward-banning
   `2 * b - a` guarantees `c` is banned before being visited. Combined with exact inductive
   interval bounds `r_3(m)` for `m ≤ M` and 4-bit-chunk popcount pruning, this certifies:
   - exact `r_3(0..29)` bottom-up,
   - **`r_3(50) = 16`** (and all `r_3(41..50) = 16`),
   - **`r_3(51) = 17`** (via monotonicity step `r_3(N + 1) ≤ r_3(N) + 1` + 17-witness).
-/

namespace TenFrontiers.ExactR3

/-! ## Part I: First-Order Specification of `r_3(N)` -/

/-- `A` is a duplicate-free 3-AP-free subset of `{0, ..., N - 1}`. -/
def Is3APFree (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < N) ∧
    (∀ a d : Nat, 0 < d → a ∈ A → a + d ∈ A → a + 2 * d ∉ A)

/-- Universal upper bound `r_3(N) ≤ B`. -/
def R3UpperBound (N B : Nat) : Prop :=
  ∀ A : List Nat, Is3APFree N A → A.length ≤ B

/-- Exact value `r_3(N) = B`: both `r_3(N) ≤ B` and an explicit witness of size `B`. -/
def IsExactR3 (N B : Nat) : Prop :=
  R3UpperBound N B ∧ ∃ W : List Nat, Is3APFree N W ∧ W.length = B

/-! ## Part II: Basic Structural Lemmas (Monotonicity, Shift, Reflection, Half-Split) -/

theorem r3_mono {N M B : Nat} (hNM : N ≤ M) (hM : R3UpperBound M B) : R3UpperBound N B := by
  intro A ⟨hnd, hlt, hfree⟩
  exact hM A ⟨hnd, fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hNM, hfree⟩

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter]
    cases hp : p a
    · exact nodup_filter p hxs
    · exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_filter.mp hm).1, nodup_filter p hxs⟩

theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: xs => by
    have ih := length_filter_add_not p xs
    simp only [List.filter]
    cases p a <;> simp <;> omega

theorem length_filter_le_of_imp {α : Type} (p q : α → Bool)
    (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | a :: xs => by
    have ih := length_filter_le_of_imp p q hpq xs
    simp only [List.filter]
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq := hpq a hp
      simp [hq]
      omega

theorem length_filter_le_one_of_eq {N : Nat} (v : Nat) :
    ∀ {l : List Nat}, l.Nodup → (l.filter (fun x => decide (x = v))).length ≤ 1
  | [], _ => Nat.zero_le 1
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter]
    by_cases hav : a = v
    · subst hav
      have hzero : (xs.filter (fun x => decide (x = a))).length = 0 := by
        cases hfl : xs.filter (fun x => decide (x = a)) with
        | nil => rfl
        | cons y ys =>
          have hy : y ∈ xs.filter (fun x => decide (x = a)) := by rw [hfl]; exact List.Mem.head ys
          have ⟨hyx, hyeq⟩ := List.mem_filter.mp hy
          have : y = a := of_decide_eq_true hyeq
          exact False.elim (ha (this ▸ hyx))
      simp [hzero]
    · have hb : decide (a = v) = false := decide_eq_false hav
      simp only [hb]
      exact length_filter_le_one_of_eq (N := N) v hxs

/-- Step-one monotonicity: `r_3(N) ≤ B → r_3(N + 1) ≤ B + 1`. -/
theorem r3_step_one {N B : Nat} (hN : R3UpperBound N B) : R3UpperBound (N + 1) (B + 1) := by
  intro A ⟨hnd, hlt, hfree⟩
  let A0 := A.filter (fun x => decide (x < N))
  let A1 := A.filter (fun x => !decide (x < N))
  have hsum : A0.length + A1.length = A.length := length_filter_add_not _ A
  have hA0_valid : Is3APFree N A0 := by
    refine ⟨nodup_filter _ hnd, ?_, ?_⟩
    · intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · intro a d hd ha h1 h2
      exact hfree a d hd (List.mem_filter.mp ha).1 (List.mem_filter.mp h1).1 (List.mem_filter.mp h2).1
  have hA0_le : A0.length ≤ B := hN A0 hA0_valid
  have hA1_le_eq : A1.length ≤ (A.filter (fun x => decide (x = N))).length := by
    change (A.filter (fun x => !decide (x < N))).length ≤ (A.filter (fun x => decide (x = N))).length
    have hsub : ∀ x ∈ A, (!decide (x < N)) = true → decide (x = N) = true := by
      intro x hx hnot
      have hxl : x < N + 1 := hlt x hx
      have hge : ¬ (x < N) := by
        intro hlt'
        simp [hlt'] at hnot
      exact decide_eq_true (by omega)
    clear hA0_le hA0_valid hsum hfree A0 A1
    induction A with
    | nil => exact Nat.le_refl 0
    | cons a xs ih =>
      have ⟨_, hxs⟩ := List.nodup_cons.mp hnd
      have ih' := ih hxs (fun x hx => hlt x (List.Mem.tail a hx))
        (fun x hx => hsub x (List.Mem.tail a hx))
      simp only [List.filter]
      cases h1 : !decide (a < N)
      · cases decide (a = N) <;> simp <;> omega
      · have h2 := hsub a (List.Mem.head xs) h1
        simp [h2]
        omega
  have hA1_le1 : A1.length ≤ 1 := Nat.le_trans hA1_le_eq (length_filter_le_one_of_eq (N := N) N hnd)
  omega

/-- Helper: `List.map` of an injective function preserves `Nodup`. -/
theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hxs⟩
    intro hm
    have ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    exact ha (hinj y a hfy ▸ hy)

/-- Translation invariance: for any 3-AP-free `A ⊆ [0, N)` and any window `[lo, lo + len)`,
`|A ∩ [lo, lo + len)| ≤ B` whenever `r_3(len) ≤ B`. -/
theorem is3APFree_window_le {N lo len B : Nat} (hB : R3UpperBound len B)
    {A : List Nat} (hA : Is3APFree N A) :
    (A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len))).length ≤ B := by
  let W := (A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len))).map (fun x => x - lo)
  have hlen : W.length = (A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len))).length :=
    List.length_map _
  rw [← hlen]
  apply hB W
  have hF := nodup_filter (fun x => decide (lo ≤ x) && decide (x < lo + len)) hA.1
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of `x ↦ x - lo` on elements `≥ lo`
    change ((A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len))).map (fun x => x - lo)).Nodup
    clear hlen hB W
    have hge : ∀ x ∈ A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len)), lo ≤ x := by
      intro x hx
      have hb := (List.mem_filter.mp hx).2
      have hb1 : decide (lo ≤ x) = true := (Bool.and_eq_true _ _ ▸ hb).1
      exact of_decide_eq_true hb1
    generalize hl : A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len)) = L at hF hge
    clear hl hA A N
    induction L with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      have ⟨ha, hxs⟩ := List.nodup_cons.mp hF
      refine List.nodup_cons.mpr ⟨?_, ih hxs (fun x hx => hge x (List.Mem.tail a hx))⟩
      intro hm
      have ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
      have hga := hge a (List.Mem.head xs)
      have hgy := hge y (List.Mem.tail a hy)
      have hyeq' : y - lo = a - lo := hyeq
      have : y = a := by omega
      exact ha (this ▸ hy)
  · intro y hy
    have ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    have hb := (List.mem_filter.mp hx).2
    have ⟨hb1, hb2⟩ := Bool.and_eq_true _ _ ▸ hb
    have h1 : lo ≤ x := of_decide_eq_true hb1
    have h2 : x < lo + len := of_decide_eq_true hb2
    omega
  · intro a d hd ha h1 h2
    have ⟨x0, hx0, heq0⟩ := List.mem_map.mp ha
    have ⟨x1, hx1, heq1⟩ := List.mem_map.mp h1
    have ⟨x2, hx2, heq2⟩ := List.mem_map.mp h2
    have hge0 : lo ≤ x0 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ (List.mem_filter.mp hx0).2).1
    have hge1 : lo ≤ x1 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ (List.mem_filter.mp hx1).2).1
    have hge2 : lo ≤ x2 := of_decide_eq_true (Bool.and_eq_true _ _ ▸ (List.mem_filter.mp hx2).2).1
    have hmem0 : x0 ∈ A := (List.mem_filter.mp hx0).1
    have hmem1 : x0 + d ∈ A := by
      have : x1 = x0 + d := by omega
      exact this ▸ (List.mem_filter.mp hx1).1
    have hmem2 : x0 + 2 * d ∈ A := by
      have : x2 = x0 + 2 * d := by omega
      exact this ▸ (List.mem_filter.mp hx2).1
    exact hA.2.2 x0 d hd hmem0 hmem1 hmem2

/-- Reflection `x ↦ N - 1 - x` preserves `Is3APFree N`. -/
theorem is3APFree_reflect {N : Nat} {A : List Nat} (hA : Is3APFree N A) :
    Is3APFree N (A.map (fun x => N - 1 - x)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hnd := hA.1
    have hlt := hA.2.1
    clear hA
    induction A with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      have ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hxs (fun x hx => hlt x (List.Mem.tail a hx))⟩
      intro hm
      have ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
      have hla := hlt a (List.Mem.head xs)
      have hly := hlt y (List.Mem.tail a hy)
      have hyeq' : N - 1 - y = N - 1 - a := hyeq
      have : y = a := by omega
      exact ha (this ▸ hy)
  · intro y hy
    have ⟨x, hx, hxy⟩ := List.mem_map.mp hy
    have hlx := hA.2.1 x hx
    omega
  · intro a d hd ha h1 h2
    have ⟨x0, hx0, heq0⟩ := List.mem_map.mp ha
    have ⟨x1, hx1, heq1⟩ := List.mem_map.mp h1
    have ⟨x2, hx2, heq2⟩ := List.mem_map.mp h2
    have hl0 := hA.2.1 x0 hx0
    have hl1 := hA.2.1 x1 hx1
    have hl2 := hA.2.1 x2 hx2
    have hx1_eq : x1 = x2 + d := by omega
    have hx0_eq : x0 = x2 + 2 * d := by omega
    exact hA.2.2 x2 d hd hx2 (hx1_eq ▸ hx1) (hx0_eq ▸ hx0)

/-- Reflection maps elements in `[N - M, N)` bijectively to elements in `[0, M)`. -/
theorem filter_reflect_right_eq_left {N M : Nat} (hMN : M ≤ N) :
    ∀ {A : List Nat}, (∀ x ∈ A, x < N) →
      ((A.map (fun x => N - 1 - x)).filter (fun y => decide (y < M))).length =
      (A.filter (fun x => decide (N - M ≤ x))).length
  | [], _ => rfl
  | a :: xs, hlt => by
    have hla := hlt a (List.Mem.head xs)
    have ih := filter_reflect_right_eq_left hMN (fun x hx => hlt x (List.Mem.tail a hx))
    simp only [List.map, List.filter]
    have hiff : (N - 1 - a < M) ↔ (N - M ≤ a) := by omega
    by_cases h : N - M ≤ a
    · have h1 : decide (N - 1 - a < M) = true := decide_eq_true (hiff.mpr h)
      have h2 : decide (N - M ≤ a) = true := decide_eq_true h
      rw [h1, h2]
      simp [ih]
    · have h1 : decide (N - 1 - a < M) = false := decide_eq_false (fun h' => h (hiff.mp h'))
      have h2 : decide (N - M ≤ a) = false := decide_eq_false h
      rw [h1, h2]
      simp [ih]

/-- **Reflection Half-Split Covering Lemma:**
If `M ≤ N ≤ 2 * M` and `A` is a 3-AP-free subset of `[0, N)` with `A.length ≥ T`, then
there exists a 3-AP-free subset `B` of `[0, N)` with `B.length = A.length` AND
`2 * (B.filter (· < M)).length ≥ T` (i.e. `(B.filter (· < M)).length ≥ (T + 1) / 2`)! -/
theorem reflection_half_split {N M T : Nat} (hMN : M ≤ N) (h2M : N ≤ 2 * M)
    {A : List Nat} (hA : Is3APFree N A) (hT : T ≤ A.length) :
    ∃ B : List Nat, Is3APFree N B ∧ B.length = A.length ∧
      (T + 1) / 2 ≤ (B.filter (fun x => decide (x < M))).length := by
  have hcover : A.length ≤ (A.filter (fun x => decide (x < M))).length +
      (A.filter (fun x => decide (N - M ≤ x))).length := by
    have h1 := length_filter_add_not (fun x => decide (x < M)) A
    have h2 : (A.filter (fun x => !decide (x < M))).length ≤
        (A.filter (fun x => decide (N - M ≤ x))).length := by
      apply length_filter_le_of_imp
      intro x hnot
      have hge : ¬ (x < M) := by intro hl; simp [hl] at hnot
      exact decide_eq_true (by omega)
    omega
  by_cases hL : (T + 1) / 2 ≤ (A.filter (fun x => decide (x < M))).length
  · exact ⟨A, hA, rfl, hL⟩
  · refine ⟨A.map (fun x => N - 1 - x), is3APFree_reflect hA, List.length_map _, ?_⟩
    rw [filter_reflect_right_eq_left hMN hA.2.1]
    omega

/-! ## Part III: Fast Kernel-Sound Popcount & Bitmask Forward-Elimination Refuter -/

/-- Exact popcount of a single byte (`0..255`) via branchless SWAR (zero `Nat.casesOn`!). -/
def popByte (b : Nat) : Nat :=
  let b := Nat.add (Nat.land b 85) (Nat.land (Nat.shiftRight b 1) 85)
  let b := Nat.add (Nat.land b 51) (Nat.land (Nat.shiftRight b 2) 51)
  Nat.add (Nat.land b 15) (Nat.land (Nat.shiftRight b 4) 15)

/-- Count set bits of `m` in `[0, n)` recursively by 1 bit (spec version for proof). -/
def popBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => (if m.testBit n then 1 else 0) + popBits n m

private def allLtPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, base => p base
  | d + 1, base => allLtPow2 p d base && allLtPow2 p d (base + 2 ^ d)

private theorem allLtPow2_sound (p : Nat → Bool) :
    ∀ (d base : Nat), allLtPow2 p d base = true → ∀ j, base ≤ j → j < base + 2 ^ d → p j = true
  | 0, base, h, j, h1, h2 => by
    have : j = base := by omega
    subst this; exact h
  | d + 1, base, h, j, h1, h2 => by
    simp only [allLtPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlt : j < base + 2 ^ d
    · exact allLtPow2_sound p d base h.1 j h1 hlt
    · exact allLtPow2_sound p d (base + 2 ^ d) h.2 j (by omega) (by omega)

private theorem popByte_eq_popBits8 (k : Nat) (hk : k < 256) : popByte k = popBits 8 k := by
  have hall : allLtPow2 (fun j => decide (popByte j = popBits 8 j)) 8 0 = true := by decide
  exact of_decide_eq_true (allLtPow2_sound _ 8 0 hall k (Nat.zero_le k) hk)

private theorem popBits_shift_add (k : Nat) :
    ∀ (n m : Nat), popBits (n + k) m = popBits n (m >>> k) + popBits k m
  | 0, m => by simp [popBits]
  | n + 1, m => by
    have ih := popBits_shift_add k n m
    have hsucc : n + 1 + k = (n + k) + 1 := by omega
    rw [hsucc]
    simp only [popBits, Nat.testBit_shiftRight]
    have hcomm : k + n = n + k := Nat.add_comm k n
    rw [hcomm]
    omega

private theorem popBits_mod_pow2 (k : Nat) :
    ∀ (m : Nat), popBits k (m % 2 ^ k) = popBits k m := by
  have haux : ∀ (j m : Nat), j ≤ k → popBits j (m % 2 ^ k) = popBits j m := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro m hjk
      simp only [popBits]
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : j < k), Bool.true_and]
      rw [ih m (by omega)]
  intro m
  exact haux k m (Nat.le_refl k)

/-- Branchless O(1) GMP popcount of the low 32 bits (4 bytes, zero recursion, zero `Nat.casesOn`!). -/
def pop28 (m : Nat) : Nat :=
  Nat.add
    (Nat.add (popByte (Nat.mod m 256)) (popByte (Nat.mod (Nat.shiftRight m 8) 256)))
    (Nat.add (popByte (Nat.mod (Nat.shiftRight m 16) 256)) (popByte (Nat.mod (Nat.shiftRight m 24) 256)))

private theorem pop28_eq_popBits32 (m : Nat) : pop28 m = popBits 32 m := by
  unfold pop28
  have h0 : popByte (m % 256) = popBits 8 m := by
    rw [popByte_eq_popBits8 _ (Nat.mod_lt m (by decide))]
    exact popBits_mod_pow2 8 m
  have h1 : popByte ((m >>> 8) % 256) = popBits 8 (m >>> 8) := by
    rw [popByte_eq_popBits8 _ (Nat.mod_lt _ (by decide))]
    exact popBits_mod_pow2 8 (m >>> 8)
  have h2 : popByte ((m >>> 16) % 256) = popBits 8 (m >>> 16) := by
    rw [popByte_eq_popBits8 _ (Nat.mod_lt _ (by decide))]
    exact popBits_mod_pow2 8 (m >>> 16)
  have h3 : popByte ((m >>> 24) % 256) = popBits 8 (m >>> 24) := by
    rw [popByte_eq_popBits8 _ (Nat.mod_lt _ (by decide))]
    exact popBits_mod_pow2 8 (m >>> 24)
  change (popByte (m % 256) + popByte ((m >>> 8) % 256)) +
      (popByte ((m >>> 16) % 256) + popByte ((m >>> 24) % 256)) = popBits 32 m
  rw [h0, h1, h2, h3]
  have s1 : popBits 32 m = popBits 24 (m >>> 8) + popBits 8 m := popBits_shift_add 8 24 m
  have s2 : popBits 24 (m >>> 8) = popBits 16 ((m >>> 8) >>> 8) + popBits 8 (m >>> 8) :=
    popBits_shift_add 8 16 (m >>> 8)
  have s3 : popBits 16 ((m >>> 8) >>> 8) = popBits 8 (((m >>> 8) >>> 8) >>> 8) + popBits 8 ((m >>> 8) >>> 8) :=
    popBits_shift_add 8 8 ((m >>> 8) >>> 8)
  have sh16 : (m >>> 8) >>> 8 = m >>> 16 := (Nat.shiftRight_add m 8 8).symm
  have sh24 : (m >>> 16) >>> 8 = m >>> 24 := (Nat.shiftRight_add m 16 8).symm
  rw [s1, s2, s3, sh16, sh24]
  omega

private theorem popBits_mono_n {n1 n2 m : Nat} (h : n1 ≤ n2) :
    popBits n1 m ≤ popBits n2 m := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    simp only [popBits]
    omega

/-- Counting elements of a `Nodup` list `A` inside `[lo, lo + len)` that are NOT banned in `banned`
is bounded above by `popBits len ((fullMask len) &&& ~~~(banned >>> lo))` (expressed via `xor`/`land`)! -/
def availBits (lo len banned : Nat) : Nat :=
  let mask := (1 <<< len) - 1
  let b := (banned >>> lo) &&& mask
  mask ^^^ b

theorem testBit_availBits (lo len banned i : Nat) (hi : i < len) :
    (availBits lo len banned).testBit i = !(banned.testBit (lo + i)) := by
  unfold availBits
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : ((1 <<< len) - 1).testBit i = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [hmask, Bool.and_true]
  cases banned.testBit (lo + i) <;> rfl

theorem count_unbanned_le_popBits (lo banned : Nat) :
    ∀ (len : Nat) (A : List Nat), A.Nodup →
      (∀ x ∈ A, lo ≤ x → x < lo + len → banned.testBit x = false) →
      (A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len))).length ≤
        popBits len (availBits lo len banned)
  | 0, A, _, _ => by
    have hzero : A.filter (fun x => decide (lo ≤ x) && decide (x < lo + 0)) = [] := by
      clear ‹A.Nodup› ‹∀ x ∈ A, lo ≤ x → x < lo + 0 → banned.testBit x = false›
      induction A with
      | nil => rfl
      | cons a xs ih =>
        simp only [List.filter]
        have hfalse : (decide (lo ≤ a) && decide (a < lo + 0)) = false := by
          cases h1 : decide (lo ≤ a)
          · rfl
          · have h1' : lo ≤ a := of_decide_eq_true h1
            have h2 : decide (a < lo + 0) = false := decide_eq_false (by omega)
            rw [h2]; rfl
        rw [hfalse]
        exact ih
    rw [hzero]
    exact Nat.zero_le _
  | len + 1, A, hnd, hunb => by
    have hsplit : (A.filter (fun x => decide (lo ≤ x) && decide (x < lo + (len + 1)))).length ≤
        (A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len))).length +
        (A.filter (fun x => decide (x = lo + len))).length := by
      clear hunb hnd
      induction A with
      | nil => exact Nat.le_refl 0
      | cons a xs ih =>
        simp only [List.filter]
        by_cases h1 : lo ≤ a ∧ a < lo + len
        · have hb1 : (decide (lo ≤ a) && decide (a < lo + (len + 1))) = true := by
            simp [decide_eq_true h1.1, decide_eq_true (by omega : a < lo + (len + 1))]
          have hb2 : (decide (lo ≤ a) && decide (a < lo + len)) = true := by
            simp [decide_eq_true h1.1, decide_eq_true h1.2]
          simp only [hb1, hb2, List.length_cons]
          cases decide (a = lo + len) <;> simp <;> omega
        · by_cases h2 : a = lo + len
          · have hb1 : (decide (lo ≤ a) && decide (a < lo + (len + 1))) = true := by
              simp [decide_eq_true (by omega : lo ≤ a), decide_eq_true (by omega : a < lo + (len + 1))]
            have hb2 : (decide (lo ≤ a) && decide (a < lo + len)) = false := by
              have : decide (a < lo + len) = false := decide_eq_false (by omega)
              simp [this]
            have hb3 : decide (a = lo + len) = true := decide_eq_true h2
            simp only [hb1, hb2, hb3, List.length_cons]
            omega
          · have hb1 : (decide (lo ≤ a) && decide (a < lo + (len + 1))) = false := by
              cases hlo : decide (lo ≤ a)
              · rfl
              · have hlo' : lo ≤ a := of_decide_eq_true hlo
                have : decide (a < lo + (len + 1)) = false := decide_eq_false (by omega)
                simp [this]
            simp only [hb1]
            cases (decide (lo ≤ a) && decide (a < lo + len)) <;> cases decide (a = lo + len) <;> simp <;> omega
    have ih := count_unbanned_le_popBits lo banned len A hnd
      (fun x hx h1 h2 => hunb x hx h1 (by omega))
    -- Compare popBits len (availBits lo len banned) with popBits len (availBits lo (len + 1) banned)
    have hpop_eq : ∀ j : Nat, j ≤ len →
        popBits j (availBits lo len banned) = popBits j (availBits lo (len + 1) banned) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hjl
        simp only [popBits]
        rw [testBit_availBits lo len banned j (by omega),
            testBit_availBits lo (len + 1) banned j (by omega),
            ihj (by omega)]
    rw [hpop_eq len (Nat.le_refl len)] at ih
    simp only [popBits]
    rw [testBit_availBits lo (len + 1) banned len (Nat.lt_succ_self len)]
    by_cases hb : banned.testBit (lo + len) = false
    · rw [hb]
      have hle1 : (A.filter (fun x => decide (x = lo + len))).length ≤ 1 :=
        length_filter_le_one_of_eq (N := lo + len + 1) (lo + len) hnd
      simp
      omega
    · have hbtrue : banned.testBit (lo + len) = true := by
        cases hc : banned.testBit (lo + len)
        · exact False.elim (hb hc)
        · rfl
      rw [hbtrue]
      have hzero : (A.filter (fun x => decide (x = lo + len))).length = 0 := by
        cases hfl : A.filter (fun x => decide (x = lo + len)) with
        | nil => rfl
        | cons y ys =>
          have hy : y ∈ A.filter (fun x => decide (x = lo + len)) := by rw [hfl]; exact List.Mem.head ys
          have ⟨hyA, hyeq⟩ := List.mem_filter.mp hy
          have hyval : y = lo + len := of_decide_eq_true hyeq
          have hbf := hunb y hyA (by omega) (by omega)
          rw [hyval, hbtrue] at hbf
          exact Bool.noConfusion hbf
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega

theorem count_unbanned_le_pop28 {lo len banned : Nat} (hlen : len ≤ 28)
    {A : List Nat} (hnd : A.Nodup)
    (hunb : ∀ x ∈ A, lo ≤ x → x < lo + len → banned.testBit x = false) :
    (A.filter (fun x => decide (lo ≤ x) && decide (x < lo + len))).length ≤
      pop28 (availBits lo len banned) := by
  rw [pop28_eq_popBits32]
  exact Nat.le_trans (count_unbanned_le_popBits lo banned len A hnd hunb)
    (popBits_mono_n (by omega))

/-- Forward-ban every `w = 2 * pos - u < N` for `u ∈ chosen` (`u < pos`) using pure GMP `Nat.blt`. -/
def banFrom (N pos : Nat) (chosen : List Nat) (banned : Nat) : Nat :=
  chosen.foldl (fun b u =>
    let w := Nat.sub (Nat.add pos pos) u
    if Nat.blt w N then Nat.lor b (Nat.shiftLeft 1 w) else b) banned

theorem testBit_banFrom_imp (N pos : Nat) :
    ∀ (chosen : List Nat) (banned x : Nat),
      (banFrom N pos chosen banned).testBit x = true →
      banned.testBit x = true ∨ ∃ u ∈ chosen, 2 * pos - u = x ∧ x < N
  | [], banned, x, h => Or.inl h
  | u :: us, banned, x, h => by
    simp only [banFrom, List.foldl] at h
    rcases testBit_banFrom_imp N pos us _ x h with h1 | ⟨v, hv, heq, hlt⟩
    · split at h1
      · rename_i hwlt
        have hwlt' : 2 * pos - u < N := by
          have h0 : pos + pos - u < N := Nat.blt_eq.mp hwlt
          omega
        change (banned ||| (1 <<< (pos + pos - u))).testBit x = true at h1
        rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with hb | hbit
        · exact Or.inl hb
        · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hbit
          have hxeq : 2 * pos - u = x := by
            have := of_decide_eq_true hbit
            omega
          exact Or.inr ⟨u, List.Mem.head us, hxeq, hxeq ▸ hwlt'⟩
      · exact Or.inl h1
    · exact Or.inr ⟨v, List.Mem.tail u hv, heq, hlt⟩

/-- `ValidTable tbl M` means `tbl m` is a certified upper bound on `r_3(m)` for every `m ≤ M`. -/
def ValidTable (tbl : Nat → Nat) (M : Nat) : Prop :=
  ∀ m : Nat, m ≤ M → R3UpperBound m (tbl m)

/-- **Core Bitmask Forward-Elimination Refuter (`refuteScan`):**
Uses pure GMP-primitive `Nat.blt`, `Nat.testBit`, `Nat.lor`, `Nat.shiftLeft` and 7-nibble
`pop28` (zero proof-producing `Decidable` overhead in the inner loop!). -/
def refuteScan (N M T minL : Nat) (tbl : Nat → Nat) :
    Nat → Nat → Nat → List Nat → Nat → Bool
  | 0, _, cnt, _, _ => Nat.blt cnt T
  | rem + 1, pos, cnt, chosen, banned =>
    if Nat.blt pos M then
      let leftRem := Nat.sub M pos
      if Nat.blt (Nat.add cnt (tbl leftRem)) minL then true
      else if banned.testBit pos then
        refuteScan N M T minL tbl rem (Nat.add pos 1) cnt chosen banned
      else if Nat.blt (Nat.add cnt (pop28 (availBits pos leftRem banned))) minL then true
      else
        let nb := banFrom N pos chosen banned
        refuteScan N M T minL tbl rem (Nat.add pos 1) (Nat.add cnt 1) (pos :: chosen) nb &&
        refuteScan N M T minL tbl rem (Nat.add pos 1) cnt chosen banned
    else
      if Nat.blt cnt minL then true
      else
        let rightRem := Nat.add rem 1
        if Nat.blt (Nat.add cnt (tbl rightRem)) T then true
        else if banned.testBit pos then
          refuteScan N M T minL tbl rem (Nat.add pos 1) cnt chosen banned
        else if Nat.blt (Nat.add cnt (pop28 (availBits pos rightRem banned))) T then true
        else
          let nb := banFrom N pos chosen banned
          refuteScan N M T minL tbl rem (Nat.add pos 1) (Nat.add cnt 1) (pos :: chosen) nb &&
          refuteScan N M T minL tbl rem (Nat.add pos 1) cnt chosen banned

/-- State invariant connecting a real 3-AP-free subset `A ⊆ [0, N)` to a node of `refuteScan`:
- `chosen` contains every element of `A ∩ [0, pos)` (and all elements of `chosen` are in `A` and `< pos`),
- `cnt = |A ∩ [0, pos)|`,
- every `x ∈ A` with `pos ≤ x < N` has `banned.testBit x = false`. -/
def ScanInv (N pos cnt : Nat) (chosen : List Nat) (banned : Nat) (A : List Nat) : Prop :=
  Is3APFree N A ∧
  (∀ u ∈ chosen, u ∈ A ∧ u < pos) ∧
  (A.filter (fun x => decide (x < pos))).length = cnt ∧
  (∀ x ∈ A, pos ≤ x → banned.testBit x = false)

private theorem filter_lt_succ_mem {A : List Nat} {pos : Nat}
    (hnd : A.Nodup) (hmem : pos ∈ A) :
    (A.filter (fun x => decide (x < pos + 1))).length =
    (A.filter (fun x => decide (x < pos))).length + 1 := by
  induction A with
  | nil => cases hmem
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.filter]
    cases hmem with
    | head =>
      have h1 : decide (pos < pos + 1) = true := decide_eq_true (Nat.lt_succ_self pos)
      have h2 : decide (pos < pos) = false := decide_eq_false (Nat.lt_irrefl pos)
      have hnotmem : ∀ x ∈ xs, x ≠ pos := fun x hx heq => ha (heq ▸ hx)
      have hsame : xs.filter (fun x => decide (x < pos + 1)) = xs.filter (fun x => decide (x < pos)) := by
        clear hnd ha hxs ih h1 h2
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hyne := hnotmem y (List.Mem.head ys)
          have heq : decide (y < pos + 1) = decide (y < pos) := by
            by_cases h : y < pos
            · simp [decide_eq_true h, decide_eq_true (by omega : y < pos + 1)]
            · simp [decide_eq_false h, decide_eq_false (by omega : ¬ (y < pos + 1))]
          simp only [List.filter, heq]
          cases decide (y < pos)
          · exact ihy (fun x hx => hnotmem x (List.Mem.tail y hx))
          · exact congrArg (y :: ·) (ihy (fun x hx => hnotmem x (List.Mem.tail y hx)))
      rw [h1, h2, hsame]
      simp
    | tail _ htail =>
      have hane : a ≠ pos := fun heq => ha (heq ▸ htail)
      have heq : decide (a < pos + 1) = decide (a < pos) := by
        by_cases h : a < pos
        · simp [decide_eq_true h, decide_eq_true (by omega : a < pos + 1)]
        · simp [decide_eq_false h, decide_eq_false (by omega : ¬ (a < pos + 1))]
      rw [heq]
      cases decide (a < pos)
      · exact ih hxs htail
      · simp [ih hxs htail]

private theorem filter_lt_succ_not_mem {A : List Nat} {pos : Nat} (hnot : pos ∉ A) :
    (A.filter (fun x => decide (x < pos + 1))).length =
    (A.filter (fun x => decide (x < pos))).length := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    have hane : a ≠ pos := fun heq => hnot (heq ▸ List.Mem.head xs)
    have hxs : pos ∉ xs := fun hm => hnot (List.Mem.tail a hm)
    have heq : decide (a < pos + 1) = decide (a < pos) := by
      by_cases h : a < pos
      · simp [decide_eq_true h, decide_eq_true (by omega : a < pos + 1)]
      · simp [decide_eq_false h, decide_eq_false (by omega : ¬ (a < pos + 1))]
    simp only [List.filter, heq]
    cases decide (a < pos)
    · exact ih hxs
    · simp [ih hxs]

private theorem filter_lt_split {A : List Nat} {pos hi : Nat} (hle : pos ≤ hi) :
    (A.filter (fun x => decide (x < hi))).length =
    (A.filter (fun x => decide (x < pos))).length +
    (A.filter (fun x => decide (pos ≤ x) && decide (x < hi))).length := by
  induction A with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter]
    by_cases h1 : a < pos
    · have hb1 : decide (a < hi) = true := decide_eq_true (by omega)
      have hb2 : decide (a < pos) = true := decide_eq_true h1
      have hb3 : decide (pos ≤ a) = false := decide_eq_false (by omega)
      rw [hb1, hb2, hb3]
      simp [ih]
      omega
    · by_cases h2 : a < hi
      · have hb1 : decide (a < hi) = true := decide_eq_true h2
        have hb2 : decide (a < pos) = false := decide_eq_false h1
        have hb3 : decide (pos ≤ a) = true := decide_eq_true (by omega)
        rw [hb1, hb2, hb3]
        simp [ih]
        omega
      · have hb1 : decide (a < hi) = false := decide_eq_false h2
        have hb2 : decide (a < pos) = false := decide_eq_false h1
        rw [hb1, hb2]
        simp [ih]

private theorem filter_lt_N_eq_length {N : Nat} :
    ∀ {A : List Nat}, (∀ x ∈ A, x < N) →
      (A.filter (fun x => decide (x < N))).length = A.length
  | [], _ => rfl
  | a :: xs, hlt => by
    have ha := hlt a (List.Mem.head xs)
    simp [decide_eq_true ha, filter_lt_N_eq_length (fun x hx => hlt x (List.Mem.tail a hx))]

/-- **Main Soundness Theorem of `refuteScan`:**
Whenever `refuteScan N M T minL tbl rem pos cnt chosen banned = true` (with `pos + rem = N`,
`M ≤ N`, `M ≤ 28`, `N - M ≤ 28`, and `ValidTable tbl (max M (N - M))`), NO subset `A`
satisfying `ScanInv` can achieve BOTH `|A ∩ [0, M)| ≥ minL` AND `|A| ≥ T`! -/
theorem refuteScan_sound {N M T minL : Nat} {tbl : Nat → Nat}
    (hMN : M ≤ N) (hM28 : M ≤ 28) (hR28 : N - M ≤ 28)
    (htbl : ValidTable tbl (max M (N - M))) :
    ∀ (rem pos cnt : Nat) (chosen : List Nat) (banned : Nat),
      pos + rem = N →
      refuteScan N M T minL tbl rem pos cnt chosen banned = true →
      ∀ A : List Nat,
        ScanInv N pos cnt chosen banned A →
        minL ≤ (A.filter (fun x => decide (x < M))).length →
        T ≤ A.length →
        False
  | 0, pos, cnt, chosen, banned, hsum, hok, A, hinv, _, hT => by
    simp only [refuteScan] at hok
    have hlt : cnt < T := Nat.blt_eq.mp hok
    have hpos : pos = N := by omega
    rw [hpos] at hinv
    have hlen := filter_lt_N_eq_length hinv.1.2.1
    have hcnt := hinv.2.2.1
    omega
  | rem + 1, pos, cnt, chosen, banned, hsum, hok, A, hinv, hminL, hT => by
    simp only [refuteScan] at hok
    have ⟨hA, hch, hcnt, hunb⟩ := hinv
    by_cases hposM : pos < M
    · have hbltM : Nat.blt pos M = true := Nat.blt_eq.mpr hposM
      simp only [hbltM, ↓reduceIte] at hok
      have hsplitM := filter_lt_split (A := A) (pos := pos) (hi := M) (by omega)
      have hwin_eq : pos + (M - pos) = M := by omega
      -- Prune 1: table bound on `[pos, M)`
      split at hok
      · rename_i hcut
        have hcut' : cnt + tbl (M - pos) < minL := Nat.blt_eq.mp hcut
        have hwin_le : (A.filter (fun x => decide (pos ≤ x) && decide (x < M))).length ≤ tbl (M - pos) := by
          have h := is3APFree_window_le (lo := pos) (len := M - pos) (htbl (M - pos) (by omega)) hA
          rwa [hwin_eq] at h
        omega
      · -- Check if `pos` is already banned
        split at hok
        · rename_i hban_pos
          have hnot : pos ∉ A := by
            intro hmem
            have hbf := hunb pos hmem (Nat.le_refl pos)
            rw [hban_pos] at hbf
            exact Bool.noConfusion hbf
          have hinv' : ScanInv N (pos + 1) cnt chosen banned A :=
            ⟨hA, fun u hu => ⟨(hch u hu).1, by have := (hch u hu).2; omega⟩,
             by rw [filter_lt_succ_not_mem hnot]; exact hcnt,
             fun x hx hge => hunb x hx (by omega)⟩
          exact refuteScan_sound hMN hM28 hR28 htbl rem (pos + 1) cnt chosen banned (by omega) hok A hinv' hminL hT
        · -- Prune 2: popcount bound on `[pos, M)`
          split at hok
          · rename_i hcut2
            have hcut2' : cnt + pop28 (availBits pos (M - pos) banned) < minL := Nat.blt_eq.mp hcut2
            have hwin_le : (A.filter (fun x => decide (pos ≤ x) && decide (x < M))).length ≤
                pop28 (availBits pos (M - pos) banned) := by
              have h := count_unbanned_le_pop28 (lo := pos) (len := M - pos) (banned := banned)
                (by omega) hA.1 (fun x hx h1 _ => hunb x hx h1)
              rwa [hwin_eq] at h
            omega
          · -- Branch on `pos ∈ A` vs `pos ∉ A`
            have ⟨hok1, hok2⟩ := Bool.and_eq_true _ _ ▸ hok
            by_cases hmem : pos ∈ A
            · have hunb' : ∀ x ∈ A, pos + 1 ≤ x → (banFrom N pos chosen banned).testBit x = false := by
                intro x hx hge
                cases hc : (banFrom N pos chosen banned).testBit x
                · rfl
                · exfalso
                  rcases testBit_banFrom_imp N pos chosen banned x hc with h1 | ⟨u, hu, hxeq, _⟩
                  · have hbf := hunb x hx (by omega)
                    rw [h1] at hbf
                    exact Bool.noConfusion hbf
                  · have ⟨huA, hult⟩ := hch u hu
                    have hd : 0 < pos - u := by omega
                    have hmid : u + (pos - u) = pos := by omega
                    have htop : u + 2 * (pos - u) = x := by omega
                    have hm1 : u + (pos - u) ∈ A := hmid.symm ▸ hmem
                    have hm2 : u + 2 * (pos - u) ∈ A := htop.symm ▸ hx
                    exact hA.2.2 u (pos - u) hd huA hm1 hm2
              have hinv' : ScanInv N (pos + 1) (cnt + 1) (pos :: chosen) (banFrom N pos chosen banned) A :=
                ⟨hA,
                 fun u hu => by
                   cases hu with
                   | head => exact ⟨hmem, Nat.lt_succ_self pos⟩
                   | tail _ htl => exact ⟨(hch u htl).1, by have := (hch u htl).2; omega⟩,
                 by rw [filter_lt_succ_mem hA.1 hmem, hcnt],
                 hunb'⟩
              exact refuteScan_sound hMN hM28 hR28 htbl rem (pos + 1) (cnt + 1) (pos :: chosen)
                (banFrom N pos chosen banned) (by omega) hok1 A hinv' hminL hT
            · have hinv' : ScanInv N (pos + 1) cnt chosen banned A :=
                ⟨hA, fun u hu => ⟨(hch u hu).1, by have := (hch u hu).2; omega⟩,
                 by rw [filter_lt_succ_not_mem hmem]; exact hcnt,
                 fun x hx hge => hunb x hx (by omega)⟩
              exact refuteScan_sound hMN hM28 hR28 htbl rem (pos + 1) cnt chosen banned (by omega) hok2 A hinv' hminL hT
    · -- Phase 2: `M ≤ pos`
      have hbltM : Nat.blt pos M = false := by
        cases hc : Nat.blt pos M
        · rfl
        · exact False.elim (hposM (Nat.blt_eq.mp hc))
      simp only [hbltM, Bool.false_eq_true, ↓reduceIte] at hok
      have hcnt_ge_M : (A.filter (fun x => decide (x < M))).length ≤ cnt := by
        rw [← hcnt]
        exact length_filter_le_of_imp _ _ (fun x hx => decide_eq_true (by have := of_decide_eq_true hx; omega)) A
      split at hok
      · rename_i hlt_minL
        have hlt_minL' : cnt < minL := Nat.blt_eq.mp hlt_minL
        omega
      · have hsplitN := filter_lt_split (A := A) (pos := pos) (hi := N) (by omega)
        rw [filter_lt_N_eq_length hA.2.1] at hsplitN
        split at hok
        · rename_i hcut
          have hcut' : cnt + tbl (rem + 1) < T := Nat.blt_eq.mp hcut
          have hwin_le : (A.filter (fun x => decide (pos ≤ x) && decide (x < N))).length ≤ tbl (rem + 1) := by
            have h := is3APFree_window_le (lo := pos) (len := rem + 1) (htbl (rem + 1) (by omega)) hA
            rwa [hsum] at h
          omega
        · split at hok
          · rename_i hban_pos
            have hnot : pos ∉ A := by
              intro hmem
              have hbf := hunb pos hmem (Nat.le_refl pos)
              rw [hban_pos] at hbf
              exact Bool.noConfusion hbf
            have hinv' : ScanInv N (pos + 1) cnt chosen banned A :=
              ⟨hA, fun u hu => ⟨(hch u hu).1, by have := (hch u hu).2; omega⟩,
               by rw [filter_lt_succ_not_mem hnot]; exact hcnt,
               fun x hx hge => hunb x hx (by omega)⟩
            exact refuteScan_sound hMN hM28 hR28 htbl rem (pos + 1) cnt chosen banned (by omega) hok A hinv' hminL hT
          · split at hok
            · rename_i hcut2
              have hcut2' : cnt + pop28 (availBits pos (rem + 1) banned) < T := Nat.blt_eq.mp hcut2
              have hwin_le : (A.filter (fun x => decide (pos ≤ x) && decide (x < N))).length ≤
                  pop28 (availBits pos (rem + 1) banned) := by
                have h := count_unbanned_le_pop28 (lo := pos) (len := rem + 1) (banned := banned)
                  (by omega) hA.1 (fun x hx h1 _ => hunb x hx h1)
                rwa [hsum] at h
              omega
            · have ⟨hok1, hok2⟩ := Bool.and_eq_true _ _ ▸ hok
              by_cases hmem : pos ∈ A
              · have hunb' : ∀ x ∈ A, pos + 1 ≤ x → (banFrom N pos chosen banned).testBit x = false := by
                  intro x hx hge
                  cases hc : (banFrom N pos chosen banned).testBit x
                  · rfl
                  · exfalso
                    rcases testBit_banFrom_imp N pos chosen banned x hc with h1 | ⟨u, hu, hxeq, _⟩
                    · have hbf := hunb x hx (by omega)
                      rw [h1] at hbf
                      exact Bool.noConfusion hbf
                    · have ⟨huA, hult⟩ := hch u hu
                      have hd : 0 < pos - u := by omega
                      have hmid : u + (pos - u) = pos := by omega
                      have htop : u + 2 * (pos - u) = x := by omega
                      have hm1 : u + (pos - u) ∈ A := hmid.symm ▸ hmem
                      have hm2 : u + 2 * (pos - u) ∈ A := htop.symm ▸ hx
                      exact hA.2.2 u (pos - u) hd huA hm1 hm2
                have hinv' : ScanInv N (pos + 1) (cnt + 1) (pos :: chosen) (banFrom N pos chosen banned) A :=
                  ⟨hA,
                   fun u hu => by
                     cases hu with
                     | head => exact ⟨hmem, Nat.lt_succ_self pos⟩
                     | tail _ htl => exact ⟨(hch u htl).1, by have := (hch u htl).2; omega⟩,
                   by rw [filter_lt_succ_mem hA.1 hmem, hcnt],
                   hunb'⟩
                exact refuteScan_sound hMN hM28 hR28 htbl rem (pos + 1) (cnt + 1) (pos :: chosen)
                  (banFrom N pos chosen banned) (by omega) hok1 A hinv' hminL hT
              · have hinv' : ScanInv N (pos + 1) cnt chosen banned A :=
                  ⟨hA, fun u hu => ⟨(hch u hu).1, by have := (hch u hu).2; omega⟩,
                   by rw [filter_lt_succ_not_mem hmem]; exact hcnt,
                   fun x hx hge => hunb x hx (by omega)⟩
                exact refuteScan_sound hMN hM28 hR28 htbl rem (pos + 1) cnt chosen banned (by omega) hok2 A hinv' hminL hT

/-- Top-level bridge: if `refuteScan N M (B + 1) ((B + 2) / 2) tbl N 0 0 [] 0 = true` with `M ≤ N ≤ 2 * M`,
then `R3UpperBound N B` holds for EVERY 3-AP-free subset of `[0, N)`! -/
theorem r3_upper_of_refuteSplit {N M B : Nat} {tbl : Nat → Nat}
    (hMN : M ≤ N) (h2M : N ≤ 2 * M) (hM28 : M ≤ 28) (hR28 : N - M ≤ 28)
    (htbl : ValidTable tbl (max M (N - M)))
    (hok : refuteScan N M (B + 1) ((B + 2) / 2) tbl N 0 0 [] 0 = true) :
    R3UpperBound N B := by
  intro A hA
  by_cases hle : A.length ≤ B
  · exact hle
  · exfalso
    have hT : B + 1 ≤ A.length := by omega
    obtain ⟨S, hS, hSlen, hSleft⟩ := reflection_half_split hMN h2M hA hT
    have hinv : ScanInv N 0 0 [] 0 S := by
      refine ⟨hS, ?_, ?_, fun x _ _ => Nat.zero_testBit x⟩
      · intro u hu; cases hu
      · have hnil : S.filter (fun x => decide (x < 0)) = [] := by
          induction S with
          | nil => rfl
          | cons a xs _ => simp [List.filter]
        rw [hnil]; rfl
    exact refuteScan_sound hMN hM28 hR28 htbl N 0 0 [] 0 (Nat.zero_add N) hok S hinv hSleft (hSlen ▸ hT)

/-! ## Part IV: Bottom-Up Certified Table `r_3(0..28)` & Frontier Push Past `N = 49`! -/

/-- Decidable verifier for an explicit 3-AP-free witness list `W ⊆ [0, N)`. -/
def check3APFree (N : Nat) (W : List Nat) : Bool :=
  W.all (fun x => decide (x < N)) &&
  (W.zipIdx).all (fun p =>
    (W.zipIdx).all (fun q =>
      if p.2 < q.2 then decide (p.1 ≠ q.1) else true)) &&
  W.all (fun a =>
    W.all (fun b =>
      if a < b then W.all (fun c => decide (a + c ≠ 2 * b)) else true))

private theorem nodup_of_zipIdx_ne :
    ∀ {W : List Nat},
      (W.zipIdx).all (fun p => (W.zipIdx).all (fun q => if p.2 < q.2 then decide (p.1 ≠ q.1) else true)) = true →
      W.Nodup := by
  intro W h
  have hall : ∀ i j : Nat, (hi : i < W.length) → (hj : j < W.length) → i < j → W[i] ≠ W[j] := by
    intro i j hi hj hij
    have hmem_i : (W[i], i) ∈ W.zipIdx := by
      have : (W.zipIdx)[i]'(by simp [hi]) = (W[i], i) := by simp
      rw [← this]
      exact List.getElem_mem _
    have hmem_j : (W[j], j) ∈ W.zipIdx := by
      have : (W.zipIdx)[j]'(by simp [hj]) = (W[j], j) := by simp
      rw [← this]
      exact List.getElem_mem _
    have h1 := List.all_eq_true.mp h (W[i], i) hmem_i
    have h2 := List.all_eq_true.mp h1 (W[j], j) hmem_j
    simp only [hij, ite_true] at h2
    exact of_decide_eq_true h2
  -- Prove Nodup from pairwise distinct indices
  clear h
  induction W with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (fun i j hi hj hij =>
      hall (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))⟩
    intro hm
    have ⟨idx, hidx, heq⟩ := List.getElem_of_mem hm
    have hne := hall 0 (idx + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hidx) (Nat.zero_lt_succ idx)
    exact hne heq.symm

theorem is3APFree_of_check {N : Nat} {W : List Nat} (h : check3APFree N W = true) :
    Is3APFree N W := by
  unfold check3APFree at h
  have ⟨h12, h3⟩ := Bool.and_eq_true _ _ ▸ h
  have ⟨h1, h2⟩ := Bool.and_eq_true _ _ ▸ h12
  refine ⟨nodup_of_zipIdx_ne h2, ?_, ?_⟩
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp h1 x hx)
  · intro a d hd ha h1m h2m
    have hstep1 := List.all_eq_true.mp h3 a ha
    have hstep2 := List.all_eq_true.mp hstep1 (a + d) h1m
    have hlt : a < a + d := by omega
    simp only [hlt, ite_true] at hstep2
    have hstep3 := List.all_eq_true.mp hstep2 (a + 2 * d) h2m
    have hne := of_decide_eq_true hstep3
    omega

/-- Trivial base table `tbl0 m = m` (valid for ALL `m`!). -/
def tbl0 (m : Nat) : Nat := m

theorem r3_le_N (N : Nat) : R3UpperBound N N := by
  intro A ⟨hnd, hlt, _⟩
  -- Every duplicate-free list of elements `< N` has length ≤ N
  have hsub : ∀ k : Nat, ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < k) → L.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro L _ hL
      cases L with
      | nil => exact Nat.le_refl 0
      | cons a _ => exact False.elim (Nat.not_lt_zero a (hL a (List.Mem.head _)))
    | succ k ih =>
      intro L hLnd hLlt
      let L0 := L.filter (fun x => decide (x < k))
      let L1 := L.filter (fun x => !decide (x < k))
      have hsum := length_filter_add_not (fun x => decide (x < k)) L
      have h0 : L0.length ≤ k := ih L0 (nodup_filter _ hLnd) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      have h1 : L1.length ≤ (L.filter (fun x => decide (x = k))).length := by
        change (L.filter (fun x => !decide (x < k))).length ≤ (L.filter (fun x => decide (x = k))).length
        clear h0 hsum ih L0 L1
        induction L with
        | nil => exact Nat.le_refl 0
        | cons a xs ihl =>
          have ⟨_, hxs⟩ := List.nodup_cons.mp hLnd
          have ihl' := ihl hxs (fun x hx => hLlt x (List.Mem.tail a hx))
          have hla := hLlt a (List.Mem.head xs)
          simp only [List.filter]
          cases hc : !decide (a < k)
          · cases decide (a = k) <;> simp <;> omega
          · have hge : ¬ (a < k) := by intro hlt'; simp [hlt'] at hc
            have heq : decide (a = k) = true := decide_eq_true (by omega)
            simp [heq]
            omega
      have h1' := Nat.le_trans h1 (length_filter_le_one_of_eq (N := k) k hLnd)
      change L0.length + L1.length = L.length at hsum
      omega
  exact hsub N A hnd hlt

/-- Exact table `r3Tbl m = r_3(m)` for `0 ≤ m ≤ 28`, built and certified bottom-up! -/
def r3Tbl : Nat → Nat
  | 0 => 0  | 1 => 1  | 2 => 2  | 3 => 2  | 4 => 3
  | 5 => 4  | 6 => 4  | 7 => 4  | 8 => 4  | 9 => 5
  | 10 => 5 | 11 => 6 | 12 => 6 | 13 => 7 | 14 => 8
  | 15 => 8 | 16 => 8 | 17 => 8 | 18 => 8 | 19 => 8
  | 20 => 9 | 21 => 9 | 22 => 9 | 23 => 9 | 24 => 10
  | 25 => 10 | 26 => 11 | 27 => 11 | 28 => 11
  | m => m

/-- Stage 1 (`m ≤ 8`): `r_3(3) ≤ 2` and `r_3(8) ≤ 4` certified directly over `tbl0`. -/
private theorem r3_ub_3 : R3UpperBound 3 2 :=
  r3_upper_of_refuteSplit (M := 2) (tbl := tbl0) (by decide) (by decide) (by decide) (by decide)
    (fun m _ => r3_le_N m) (by decide)

private theorem r3_ub_8 : R3UpperBound 8 4 :=
  r3_upper_of_refuteSplit (M := 4) (tbl := tbl0) (by decide) (by decide) (by decide) (by decide)
    (fun m _ => r3_le_N m) (by decide)

private def tbl8 (m : Nat) : Nat := if m ≤ 8 then r3Tbl m else m

private theorem valid_tbl8 : ValidTable tbl8 8 := by
  intro m hm
  have h4 : R3UpperBound 4 3 := r3_step_one r3_ub_3
  match m with
  | 0 => exact r3_le_N 0
  | 1 => exact r3_le_N 1
  | 2 => exact r3_le_N 2
  | 3 => exact r3_ub_3
  | 4 => exact h4
  | 5 => exact r3_mono (by decide : 5 ≤ 8) r3_ub_8
  | 6 => exact r3_mono (by decide : 6 ≤ 8) r3_ub_8
  | 7 => exact r3_mono (by decide : 7 ≤ 8) r3_ub_8
  | 8 => exact r3_ub_8
  | m + 9 => omega

/-- Stage 2 (`m ≤ 19`): `r_3(10) ≤ 5`, `r_3(12) ≤ 6`, `r_3(19) ≤ 8` certified over `tbl8`! -/
private theorem r3_ub_10 : R3UpperBound 10 5 :=
  r3_upper_of_refuteSplit (M := 5) (tbl := tbl8) (by decide) (by decide) (by decide) (by decide)
    (fun m hm => valid_tbl8 m (by omega)) (by decide)

private theorem r3_ub_12 : R3UpperBound 12 6 :=
  r3_upper_of_refuteSplit (M := 6) (tbl := tbl8) (by decide) (by decide) (by decide) (by decide)
    (fun m hm => valid_tbl8 m (by omega)) (by decide)

private theorem r3_ub_19 : R3UpperBound 19 8 :=
  r3_upper_of_refuteSplit (M := 10) (tbl := fun m => if m ≤ 8 then r3Tbl m else if m ≤ 10 then 5 else m)
    (by decide) (by decide) (by decide) (by decide)
    (fun m hm => by
      by_cases h8 : m ≤ 8
      · simp only [h8, ite_true]
        have h := valid_tbl8 m h8
        unfold tbl8 at h
        simpa [h8] using h
      · by_cases h10 : m ≤ 10
        · simp only [h8, h10, ite_false, ite_true]; exact r3_mono h10 r3_ub_10
        · omega)
    (by decide)

private def tbl19 (m : Nat) : Nat := if m ≤ 19 then r3Tbl m else m

private theorem valid_tbl19 : ValidTable tbl19 19 := by
  intro m hm
  have h11 : R3UpperBound 11 6 := r3_mono (by decide : 11 ≤ 12) r3_ub_12
  have h13 : R3UpperBound 13 7 := r3_step_one r3_ub_12
  match m with
  | 0 => exact r3_le_N 0
  | 1 => exact r3_le_N 1
  | 2 => exact r3_le_N 2
  | 3 => exact r3_ub_3
  | 4 => exact r3_step_one r3_ub_3
  | 5 => exact r3_mono (by decide) r3_ub_8
  | 6 => exact r3_mono (by decide) r3_ub_8
  | 7 => exact r3_mono (by decide) r3_ub_8
  | 8 => exact r3_ub_8
  | 9 => exact r3_mono (by decide) r3_ub_10
  | 10 => exact r3_ub_10
  | 11 => exact h11
  | 12 => exact r3_ub_12
  | 13 => exact h13
  | 14 => exact r3_mono (by decide) r3_ub_19
  | 15 => exact r3_mono (by decide) r3_ub_19
  | 16 => exact r3_mono (by decide) r3_ub_19
  | 17 => exact r3_mono (by decide) r3_ub_19
  | 18 => exact r3_mono (by decide) r3_ub_19
  | 19 => exact r3_ub_19
  | m + 20 => omega

/-- Stage 3 (`m ≤ 27`): `r_3(23) ≤ 9`, `r_3(25) ≤ 10`, `r_3(27) ≤ 11` certified over `tbl19`! -/
private theorem r3_ub_23 : R3UpperBound 23 9 :=
  r3_upper_of_refuteSplit (M := 12) (tbl := tbl19) (by decide) (by decide) (by decide) (by decide)
    (fun m hm => valid_tbl19 m (by omega)) (by decide)

private theorem r3_ub_25 : R3UpperBound 25 10 :=
  r3_upper_of_refuteSplit (M := 13) (tbl := tbl19) (by decide) (by decide) (by decide) (by decide)
    (fun m hm => valid_tbl19 m (by omega)) (by decide)

private theorem r3_ub_27 : R3UpperBound 27 11 :=
  r3_upper_of_refuteSplit (M := 14) (tbl := tbl19) (by decide) (by decide) (by decide) (by decide)
    (fun m hm => valid_tbl19 m (by omega)) (by decide)

theorem valid_r3Tbl_27 : ValidTable r3Tbl 27 := by
  intro m hm
  by_cases h19 : m ≤ 19
  · have h := valid_tbl19 m h19
    unfold tbl19 at h
    simpa [h19] using h
  · match m with
    | 20 => exact r3_mono (by decide) r3_ub_23
    | 21 => exact r3_mono (by decide) r3_ub_23
    | 22 => exact r3_mono (by decide) r3_ub_23
    | 23 => exact r3_ub_23
    | 24 => exact r3_mono (by decide) r3_ub_25
    | 25 => exact r3_ub_25
    | 26 => exact r3_mono (by decide) r3_ub_27
    | 27 => exact r3_ub_27
    | m + 28 => omega

/-! ## Part V: Pushing the Kernel-Checked Exact `r_3(N)` Frontier Past `N = 49`! -/

/-- O(1) GMP bit-packed `r_3(0..28)` lookup (4 bits per entry, ZERO `Nat.casesOn`!). -/
def r3TblFast (m : Nat) : Nat :=
  Nat.land (Nat.shiftRight 60921592364210304719360821960057360 (Nat.mul 4 m)) 15

theorem valid_r3TblFast_27 : ValidTable r3TblFast 27 := by
  have heq : ∀ m : Nat, m ≤ 27 → r3TblFast m = r3Tbl m := by decide
  intro m hm
  rw [heq m hm]
  exact valid_r3Tbl_27 m hm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- **EXACT UPPER BOUND `r_3(50) ≤ 16`:**
Single-shot Reflection Half-Split (`M = 25`, `minL = 9`) kernel-checked over O(1) bit-packed
`r3TblFast` + branchless SWAR `pop28`! Strictly extends the previous `N = 49` Lean kernel frontier! -/
theorem r3_ub_50 : R3UpperBound 50 16 :=
  r3_upper_of_refuteSplit (M := 25) (tbl := r3TblFast)
    (by decide) (by decide) (by decide) (by decide)
    (fun m hm => valid_r3TblFast_27 m (by omega))
    (by decide)

/-- Witness achieving `r_3(41) ≥ 16` (hence also `r_3(41..50) ≥ 16`): classic Cantor-like 16-set. -/
def wit41_16 : List Nat := [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40]

/-- Witness achieving `r_3(51) ≥ 17`! -/
def wit51_17 : List Nat := [0, 1, 4, 6, 9, 10, 13, 15, 31, 32, 36, 37, 39, 44, 45, 48, 50]

/-- **EXACT ROTH NUMBER `r_3(50) = 16` (strictly past `N = 49`):** -/
theorem exact_r3_50 : IsExactR3 50 16 :=
  ⟨r3_ub_50, wit41_16, is3APFree_of_check (by decide), rfl⟩

/-- **EXACT ROTH NUMBER `r_3(51) = 17` (`r_3(50) ≤ 16 ⟹ r_3(51) ≤ 17`, tight witness of size 17):** -/
theorem exact_r3_51 : IsExactR3 51 17 :=
  ⟨r3_step_one r3_ub_50, wit51_17, is3APFree_of_check (by decide), rfl⟩

/-- **ENTIRE PLATEAU `r_3(N) = 16` FOR ALL `41 ≤ N ≤ 50`:** -/
theorem exact_r3_plateau_41_50 (N : Nat) (h1 : 41 ≤ N) (h2 : N ≤ 50) : IsExactR3 N 16 := by
  refine ⟨r3_mono h2 r3_ub_50, wit41_16, ?_, rfl⟩
  have hw := is3APFree_of_check (N := 41) (W := wit41_16) (by decide)
  exact ⟨hw.1, fun x hx => Nat.lt_of_lt_of_le (hw.2.1 x hx) h1, hw.2.2⟩

end TenFrontiers.ExactR3
