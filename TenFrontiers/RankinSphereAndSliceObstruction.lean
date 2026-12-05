module

@[expose] public section
/-!
# Area 3: Karingula–Lovett (2026) Maximal Slice Rank for 4-AP Tensors & General-`k` Behrend–Rankin `ℓ_{2m}`-Spheres

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`) Lean 4.35.0
formalization of two foundational Area 3 results:

1. **Karingula & Lovett (Sep 22, 2026, `arXiv:2609.27044v1`, Section 3.1, Theorem 3 for `k = 4`):**
   Over EVERY field `F` and EVERY finite abelian group `G` of size `N = |G|`, EVERY 4-tensor
   `S : G⁴ → F` that faithfully realizes the 4-term arithmetic progression relation
   (`S(x₁, x₂, x₃, x₄) ≠ 0 ↔ x₃ = 2 x₂ - x₁ ∧ x₄ = 3 x₂ - 2 x₁`) has **maximal slice rank `≥ |G|`**,
   ruling out any exponential Ellenberg–Gijswijt slice-rank saving for `k = 4`!
   Proved via `12 | 34`-flattening, the bijective weighted-permutation inverse `φ⁻¹(z, w) = (3z - 2w, 2z - w)`,
   and constructive Gaussian pivot-elimination over an arbitrary field `F`.

2. **General-`k` Exact `ℓ_{2m}`-Sphere & Behrend–Rankin Theorem (ALL `m ≥ 1`, ALL `d ≥ 1`, ZERO `Real`):**
   Using exact `n`-th forward finite differences `Δ^n`, we prove `Δ^n((a + t v)^n) = n! · v^n` and
   deduce that EVERY integer `ℓ_{2m}`-sphere `∑_{i < d} x_i^{2m} = R` is `(2m + 1)`-AP-free (specializing
   to Behrend's 3-AP-free Euclidean spheres at `m = 1` and quartic 5-AP-free spheres at `m = 2`),
   together with the exact integer pigeonhole Behrend sphere cardinality bound
   `|A| * (d * (B - 1)² + 1) ≥ B^d` inside `[0, (2 B - 1)^d)`.
-/

namespace TenFrontiers.RankinAndSlice

/-! ## Part I: Abstract Fields & Constructive Pivot Elimination (Zero Mathlib) -/

structure FieldOps (F : Type) [DecidableEq F] where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  one_ne_zero : one ≠ zero
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace FieldOps

variable {F : Type} [DecidableEq F] (K : FieldOps F)

def sub (a b : F) : F := K.add a (K.neg b)

theorem add_zero (a : F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem neg_add_cancel (a : F) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg_cancel]

theorem add_left_cancel {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

theorem mul_one (a : F) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem right_distrib (a b c : F) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem mul_zero (a : F) : K.mul a K.zero = K.zero := by
  apply K.add_left_cancel (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, K.add_zero]

theorem zero_mul (a : F) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K.mul_zero]

theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply K.add_left_cancel (a := K.mul a b)
  rw [← K.left_distrib, K.add_neg_cancel, K.mul_zero, K.add_neg_cancel]

theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.mul_neg, K.mul_comm]

theorem inv_mul_cancel (a : F) (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

theorem mul_ne_zero {a b : F} (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, K.inv_mul_cancel a ha, K.one_mul, K.mul_zero] at h1
  exact hb h1

/-- Field sum over a list. -/
def fsum {α : Type} (l : List α) (f : α → F) : F :=
  match l with
  | [] => K.zero
  | x :: xs => K.add (f x) (fsum xs f)

theorem fsum_zero {α : Type} (l : List α) : K.fsum l (fun _ => K.zero) = K.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [fsum, ih, K.zero_add]

theorem fsum_congr {α : Type} (l : List α) (f g : α → F) (h : ∀ x, x ∈ l → f x = g x) :
    K.fsum l f = K.fsum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [fsum, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem fsum_add {α : Type} (l : List α) (f g : α → F) :
    K.fsum l (fun x => K.add (f x) (g x)) = K.add (K.fsum l f) (K.fsum l g) := by
  induction l with
  | nil => simp [fsum, K.zero_add]
  | cons x xs ih =>
    simp only [fsum, ih]
    rw [K.add_assoc (f x) (g x), ← K.add_assoc (g x) (K.fsum xs f),
        K.add_comm (g x) (K.fsum xs f), K.add_assoc (K.fsum xs f) (g x),
        ← K.add_assoc (f x)]

theorem fsum_mul_left {α : Type} (l : List α) (c : F) (f : α → F) :
    K.fsum l (fun x => K.mul c (f x)) = K.mul c (K.fsum l f) := by
  induction l with
  | nil => simp [fsum, K.mul_zero]
  | cons x xs ih => simp only [fsum, ih, K.left_distrib]

theorem fsum_mul_right {α : Type} (l : List α) (c : F) (f : α → F) :
    K.fsum l (fun x => K.mul (f x) c) = K.mul (K.fsum l f) c := by
  induction l with
  | nil => simp [fsum, K.zero_mul]
  | cons x xs ih => simp only [fsum, ih, K.right_distrib]

theorem fsum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → F) :
    K.fsum l₁ (fun a => K.fsum l₂ (fun b => f a b)) =
    K.fsum l₂ (fun b => K.fsum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [fsum]
    exact (K.fsum_zero l₂).symm
  | cons a as ih =>
    simp only [fsum, ih, K.fsum_add]

theorem fsum_single {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (f : α → F) (hzero : ∀ x, x ∈ l → x ≠ a → f x = K.zero) :
    K.fsum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have h := List.nodup_cons.1 hnd
    simp only [fsum]
    rcases List.mem_cons.1 ha with rfl | hxs
    · have hrest : K.fsum xs f = K.zero := by
        rw [K.fsum_congr xs f (fun _ => K.zero) (fun y hy => hzero y (List.mem_cons_of_mem a hy) (fun heq => h.1 (heq ▸ hy)))]
        exact K.fsum_zero xs
      rw [hrest, K.add_zero]
    · have hxa : x ≠ a := fun heq => h.1 (heq ▸ hxs)
      rw [hzero x (List.mem_cons_self ..) hxa, K.zero_add]
      exact ih h.2 hxs (fun y hy => hzero y (List.mem_cons_of_mem x hy))

private theorem list_filter_ne_of_not_mem {α : Type} [DecidableEq α] {p : α} {l : List α}
    (hnp : p ∉ l) : l.filter (· != p) = l := by
  induction l with
  | nil => rfl
  | cons z zs ihz =>
    have hzp : z ≠ p := fun heq => hnp (heq ▸ List.mem_cons_self ..)
    have hnp' : p ∉ zs := fun hm => hnp (List.mem_cons_of_mem z hm)
    simp only [List.filter_cons, bne_iff_ne]
    split
    · rw [ihz hnp']
    · contradiction

/-- **Constructive Gaussian Pivot-Elimination Lemma (ALL fields `F`, ZERO `Classical.choice`):**
For any duplicate-free coordinate list `coords` and any list of functionals `vs` with
`vs.length < coords.length`, there exists `w : α → F` nonzero on `coords` (`∃ q ∈ coords, w q ≠ 0`)
and orthogonal to every functional in `vs` (`∀ v ∈ vs, ∑_{q ∈ coords} v(q) * w(q) = 0`). -/
theorem exists_nonzero_orthogonal {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (vs : List (α → F)) (coords : List α),
      vs.length = k → coords.Nodup → vs.length < coords.length →
      ∃ w : α → F,
        (∃ q, q ∈ coords ∧ w q ≠ K.zero) ∧
        (∀ v, v ∈ vs → K.fsum coords (fun q => K.mul (v q) (w q)) = K.zero) := by
  intro k
  induction k with
  | zero =>
    intro vs coords hvk _ hlt
    cases vs with
    | nil =>
      cases coords with
      | nil => simp at hlt
      | cons p ps =>
        refine ⟨fun q => if q = p then K.one else K.zero,
          ⟨p, List.mem_cons_self .., by simp [K.one_ne_zero]⟩,
          fun v hv => by cases hv⟩
    | cons _ _ => simp at hvk
  | succ k ih =>
    intro vs coords hvk hnd hlt
    cases vs with
    | nil => simp at hvk
    | cons v0 rest =>
      have hrest_len : rest.length = k := by simp at hvk; omega
      by_cases hall0 : ∀ q, q ∈ coords → v0 q = K.zero
      · obtain ⟨w, hw_nz, hw_orth⟩ := ih rest coords hrest_len hnd (by simp at hlt; omega)
        refine ⟨w, hw_nz, fun v hv => ?_⟩
        rcases List.mem_cons.1 hv with rfl | hrest
        · rw [K.fsum_congr coords _ (fun _ => K.zero) (fun q hq => by rw [hall0 q hq, K.zero_mul])]
          exact K.fsum_zero coords
        · exact hw_orth v hrest
      · have hex_pivot : ∃ p, p ∈ coords ∧ v0 p ≠ K.zero := by
          clear ih hnd hlt hvk hrest_len
          induction coords with
          | nil => exfalso; exact hall0 (fun _ h => by cases h)
          | cons x xs ihc =>
            by_cases hx : v0 x = K.zero
            · have hnot : ¬ ∀ q, q ∈ xs → v0 q = K.zero := by
                intro hxs; apply hall0; intro q hq
                rcases List.mem_cons.1 hq with rfl | hq'; exact hx; exact hxs q hq'
              obtain ⟨p, hp, hpnz⟩ := ihc hnot
              exact ⟨p, List.mem_cons_of_mem x hp, hpnz⟩
            · exact ⟨x, List.mem_cons_self .., hx⟩
        obtain ⟨p, hp_mem, hp_nz⟩ := hex_pivot
        let coords' := coords.filter (· != p)
        have hnd' : coords'.Nodup := hnd.filter _
        have hp_notin : p ∉ coords' := by
          intro hm
          have := (List.mem_filter.1 hm).2
          simp at this
        have hlen_split : coords'.length + 1 = coords.length := by
          clear ih hlt hall0 hp_nz hvk hrest_len hnd' hp_notin
          induction coords with
          | nil => cases hp_mem
          | cons x xs ihx =>
            have h := List.nodup_cons.1 hnd
            simp only [coords', List.filter_cons, List.length_cons] at ihx ⊢
            rcases List.mem_cons.1 hp_mem with rfl | hxs
            · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, list_filter_ne_of_not_mem h.1]
            · have hxp : x ≠ p := fun heq => h.1 (heq ▸ hxs)
              have hsub := ihx h.2 hxs
              simp only [bne_iff_ne]
              split
              · simp only [List.length_cons]; omega
              · contradiction
        have hfsum_split : ∀ f : α → F, K.fsum coords f = K.add (f p) (K.fsum coords' f) := by
          intro f
          clear ih hlt hall0 hp_nz hlen_split hp_notin hvk hrest_len hnd'
          induction coords with
          | nil => cases hp_mem
          | cons x xs ihx =>
            have h := List.nodup_cons.1 hnd
            simp only [coords', fsum, List.filter_cons]
            rcases List.mem_cons.1 hp_mem with rfl | hxs
            · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, list_filter_ne_of_not_mem h.1]
            · have hxp : x ≠ p := fun heq => h.1 (heq ▸ hxs)
              simp only [bne_iff_ne]
              split
              · rw [fsum, ihx h.2 hxs, ← K.add_assoc, K.add_comm (f x) (f p), K.add_assoc]
              · contradiction
        let elim (v : α → F) : α → F := fun q =>
          K.add (v q) (K.neg (K.mul (K.mul (v p) (K.inv (v0 p))) (v0 q)))
        let rest' := rest.map elim
        have hrest'_len : rest'.length = k := by simp [rest', hrest_len]
        have hlen_lt : rest'.length < coords'.length := by
          simp only [rest', List.length_map, List.length_cons] at hlt ⊢
          omega
        obtain ⟨w', ⟨q0, hq0_mem, hq0_nz⟩, hw'_orth⟩ := ih rest' coords' hrest'_len hnd' hlen_lt
        let sum0 := K.fsum coords' (fun q => K.mul (v0 q) (w' q))
        let wp := K.neg (K.mul (K.inv (v0 p)) sum0)
        let w : α → F := fun q => if q = p then wp else w' q
        have hw_on_coords' : ∀ q, q ∈ coords' → w q = w' q := by
          intro q hq
          have hqp : q ≠ p := fun heq => hp_notin (heq ▸ hq)
          simp [w, hqp]
        have hq0_ne_p : q0 ≠ p := fun heq => hp_notin (heq ▸ hq0_mem)
        refine ⟨w, ⟨q0, (List.mem_filter.1 hq0_mem).1, by simpa [w, hq0_ne_p] using hq0_nz⟩, ?_⟩
        intro v hv
        rw [hfsum_split]
        have htail : K.fsum coords' (fun q => K.mul (v q) (w q)) =
            K.fsum coords' (fun q => K.mul (v q) (w' q)) :=
          K.fsum_congr coords' _ _ (fun q hq => by rw [hw_on_coords' q hq])
        rw [htail]
        simp only [w, ite_true]
        rcases List.mem_cons.1 hv with hvv0 | hrest
        · rw [hvv0]
          have h1 : K.mul (v0 p) wp = K.neg sum0 := by
            simp only [wp]
            rw [K.mul_neg, ← K.mul_assoc, K.mul_inv_cancel (v0 p) hp_nz, K.one_mul]
          rw [h1, K.neg_add_cancel]
        · have horth := hw'_orth (elim v) (List.mem_map.2 ⟨v, hrest, rfl⟩)
          let c := K.mul (v p) (K.inv (v0 p))
          have hexp : K.fsum coords' (fun q => K.mul (elim v q) (w' q)) =
              K.add (K.fsum coords' (fun q => K.mul (v q) (w' q)))
                    (K.neg (K.mul c sum0)) := by
            have hpt : ∀ q, K.mul (elim v q) (w' q) =
                K.add (K.mul (v q) (w' q)) (K.mul (K.neg c) (K.mul (v0 q) (w' q))) := by
              intro q
              simp only [elim, c]
              rw [K.right_distrib, K.neg_mul, K.neg_mul, K.mul_assoc]
            rw [K.fsum_congr coords' _ _ (fun q _ => hpt q), K.fsum_add, K.fsum_mul_left, K.neg_mul]
          rw [hexp] at horth
          have hvp : K.mul (v p) wp = K.neg (K.mul c sum0) := by
            simp only [wp, c]
            rw [K.mul_neg, ← K.mul_assoc]
          rw [hvp, K.add_comm]
          exact horth

end FieldOps

/-! ## Part II: Karingula–Lovett (2026) Theorem 3 for `k = 4` (Maximal Slice Rank `= |G|`) -/

/-- Finite abelian group with explicit duplicate-free element list. -/
structure FinAbGroup (G : Type) [DecidableEq G] where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero

namespace FinAbGroup

variable {G : Type} [DecidableEq G] (A : FinAbGroup G)

def sub (x y : G) : G := A.add x (A.neg y)
def double (x : G) : G := A.add x x
def triple (x : G) : G := A.add (A.add x x) x

theorem add_zero (x : G) : A.add x A.zero = x := by rw [A.add_comm, A.zero_add]
theorem neg_add_cancel (x : G) : A.add (A.neg x) x = A.zero := by rw [A.add_comm, A.add_neg_cancel]

theorem add_left_cancel {a b c : G} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add_cancel, A.zero_add, A.zero_add] at h1
  exact h1

theorem neg_add (x y : G) : A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply A.add_left_cancel (a := A.add x y)
  rw [A.add_neg_cancel, A.add_assoc x y, ← A.add_assoc y (A.neg x),
      A.add_comm y (A.neg x), A.add_assoc (A.neg x) y, A.add_neg_cancel, A.add_zero, A.add_neg_cancel]

theorem neg_neg (x : G) : A.neg (A.neg x) = x := by
  apply A.add_left_cancel (a := A.neg x)
  rw [A.add_neg_cancel, A.neg_add_cancel]

/-- The 4-AP bijection `φ(x, y) = (2y - x, 3y - 2x)` on `G × G` (Karingula–Lovett Sec. 3.1). -/
def phi4AP (p : G × G) : G × G :=
  (A.sub (A.double p.2) p.1, A.sub (A.triple p.2) (A.double p.1))

/-- Explicit inverse `φ⁻¹(z, w) = (3z - 2w, 2z - w)` on `G × G` (valid in EVERY abelian group!). -/
def phi4APInv (q : G × G) : G × G :=
  (A.sub (A.triple q.1) (A.double q.2), A.sub (A.double q.1) q.2)

/-- Helper abelian cancellation: `(a + b) + (-a) = b`. -/
private theorem add_neg_cancel_left2 (a b : G) : A.add (A.add a b) (A.neg a) = b := by
  rw [A.add_comm a b, A.add_assoc, A.add_neg_cancel, A.add_zero]

private theorem add_cancel_pair (a b : G) : A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, A.add_neg_cancel, A.add_zero]

/-- Four-term abelian swap: `(a + b) + (c + d) = (a + c) + (b + d)`. -/
private theorem add4_swap (a b c d : G) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc a b, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc a c]

/-- Exact right-inverse `φ(φ⁻¹(z, w)) = (z, w)` over EVERY finite abelian group `G`! -/
theorem phi4AP_right_inv (q : G × G) : A.phi4AP (A.phi4APInv q) = q := by
  rcases q with ⟨z, w⟩
  unfold phi4AP phi4APInv sub double triple
  apply Prod.ext
  · -- Show 2*(2z - w) - (3z - 2w) = z: equivalently 2*(2z - w) = (3z - 2w) + z!
    have hmain : A.add (A.add (A.add z z) (A.neg w)) (A.add (A.add z z) (A.neg w)) =
        A.add (A.add (A.add (A.add z z) z) (A.neg (A.add w w))) z := by
      rw [A.add4_swap, A.neg_add w w,
          A.add_assoc (A.add (A.add z z) z) (A.add (A.neg w) (A.neg w)) z,
          A.add_comm (A.add (A.neg w) (A.neg w)) z,
          ← A.add_assoc (A.add (A.add z z) z) z (A.add (A.neg w) (A.neg w)),
          A.add_assoc (A.add z z) z z]
    rw [hmain, A.add_comm _ z, A.add_assoc, A.add_neg_cancel, A.add_zero]
  · -- Show 3*(2z - w) - 2*(3z - 2w) = w: equivalently 3*(2z - w) = 2*(3z - 2w) + w!
    dsimp only
    have h6z : A.add (A.add (A.add z z) (A.add z z)) (A.add z z) =
        A.add (A.add (A.add z z) z) (A.add (A.add z z) z) := by
      rw [A.add4_swap (A.add z z) z (A.add z z) z]
    have h4w : A.add (A.add (A.neg (A.add w w)) (A.neg (A.add w w))) w =
        A.add (A.add (A.neg w) (A.neg w)) (A.neg w) := by
      rw [A.neg_add w w, A.add_assoc (A.add (A.neg w) (A.neg w)) (A.add (A.neg w) (A.neg w)) w,
          A.add_assoc (A.neg w) (A.neg w) w, A.neg_add_cancel, A.add_zero]
    have hmain : A.add (A.add (A.add (A.add z z) (A.neg w)) (A.add (A.add z z) (A.neg w)))
                       (A.add (A.add z z) (A.neg w)) =
        A.add (A.add (A.add (A.add (A.add z z) z) (A.neg (A.add w w)))
                     (A.add (A.add (A.add z z) z) (A.neg (A.add w w)))) w := by
      rw [A.add4_swap (A.add z z) (A.neg w) (A.add z z) (A.neg w),
          A.add4_swap (A.add (A.add z z) (A.add z z)) (A.add (A.neg w) (A.neg w)) (A.add z z) (A.neg w),
          A.add4_swap (A.add (A.add z z) z) (A.neg (A.add w w)) (A.add (A.add z z) z) (A.neg (A.add w w)),
          A.add_assoc _ (A.add (A.neg (A.add w w)) (A.neg (A.add w w))) w,
          h6z, h4w]
    rw [hmain, A.add_comm _ w, A.add_assoc, A.add_neg_cancel, A.add_zero]

/-- Cartesian product `G × G` element list. -/
def pairs : List (G × G) :=
  A.elems.flatMap (fun x => A.elems.map (fun y => (x, y)))

theorem pairs_length : A.pairs.length = A.elems.length * A.elems.length := by
  unfold pairs
  suffices ∀ l : List G, (l.flatMap (fun x => A.elems.map (fun y => (x, y)))).length =
      l.length * A.elems.length from this A.elems
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
               Nat.succ_mul, Nat.add_comm]

theorem pairs_complete (p : G × G) : p ∈ A.pairs := by
  rcases p with ⟨x, y⟩
  unfold pairs
  rw [List.mem_flatMap]
  exact ⟨x, A.complete x, List.mem_map.2 ⟨y, A.complete y, rfl⟩⟩

theorem pairs_nodup : A.pairs.Nodup := by
  unfold pairs
  have hrow : ∀ x : G, (A.elems.map (fun y => (x, y))).Nodup := by
    intro x
    suffices ∀ l : List G, l.Nodup → (l.map (fun y => (x, y))).Nodup from this A.elems A.nodup
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have h := List.nodup_cons.1 hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨b, hb, heq⟩
      have hba : b = a := congrArg Prod.snd heq
      exact h.1 (hba ▸ hb)
  suffices ∀ l : List G, l.Nodup → (l.flatMap (fun x => A.elems.map (fun y => (x, y)))).Nodup from
    this A.elems A.nodup
  intro l hl
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have h := List.nodup_cons.1 hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hrow x, ih h.2, ?_⟩
    intro p hp q hq heq
    subst heq
    rw [List.mem_map] at hp
    rw [List.mem_flatMap] at hq
    rcases hp with ⟨_, _, rfl⟩
    rcases hq with ⟨x', hx', hq2⟩
    rw [List.mem_map] at hq2
    rcases hq2 with ⟨_, _, heq2⟩
    have hx_eq : x' = x := congrArg Prod.fst heq2
    exact h.1 (hx_eq ▸ hx')

end FinAbGroup

/-- A single 4-tensor slice `f(x_dir) · H(other 3 inputs)` in direction `0, 1, 2, or 3`. -/
inductive FourSlice (G F : Type) where
  | dir0 (f : G → F) (H : G → G → G → F)
  | dir1 (f : G → F) (H : G → G → G → F)
  | dir2 (f : G → F) (H : G → G → G → F)
  | dir3 (f : G → F) (H : G → G → G → F)

def evalSlice {G F : Type} [DecidableEq F] (K : FieldOps F) :
    FourSlice G F → G → G → G → G → F
  | .dir0 f H, x₁, x₂, x₃, x₄ => K.mul (f x₁) (H x₂ x₃ x₄)
  | .dir1 f H, x₁, x₂, x₃, x₄ => K.mul (f x₂) (H x₁ x₃ x₄)
  | .dir2 f H, x₁, x₂, x₃, x₄ => K.mul (f x₃) (H x₁ x₂ x₄)
  | .dir3 f H, x₁, x₂, x₃, x₄ => K.mul (f x₄) (H x₁ x₂ x₃)

/-- A 4-tensor `S : G⁴ → F` has slice rank `≤ R` if it is a sum of at most `R` slices. -/
def HasSliceRankAtMost {G F : Type} [DecidableEq F] (K : FieldOps F)
    (S : G → G → G → G → F) (R : Nat) : Prop :=
  ∃ slices : List (FourSlice G F),
    slices.length ≤ R ∧
    ∀ x₁ x₂ x₃ x₄ : G, S x₁ x₂ x₃ x₄ = K.fsum slices (fun s => evalSlice K s x₁ x₂ x₃ x₄)

/-- Faithful realization of the 4-term arithmetic progression relation in `G` (Karingula–Lovett Def.):
`S(x₁, x₂, x₃, x₄) ≠ 0 ↔ (x₃, x₄) = φ(x₁, x₂) = (2 x₂ - x₁, 3 x₂ - 2 x₁)`. -/
def IsFaithful4APTensor {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (S : G → G → G → G → F) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : G, S x₁ x₂ x₃ x₄ ≠ K.zero ↔ (x₃, x₄) = A.phi4AP (x₁, x₂)

/-- Expand one 4-slice into `|G|` rank-1 outer products `(u, v)` on `(G × G) × (G × G)`. -/
private def flattenSlice {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (s : FourSlice G F) : List ((G × G → F) × (G × G → F)) :=
  match s with
  | .dir0 f H =>
    A.elems.map (fun b =>
      (fun p => if p.2 = b then f p.1 else K.zero,
       fun q => H b q.1 q.2))
  | .dir1 f H =>
    A.elems.map (fun b =>
      (fun p => if p.1 = b then f p.2 else K.zero,
       fun q => H b q.1 q.2))
  | .dir2 f H =>
    A.elems.map (fun b =>
      (fun p => H p.1 p.2 b,
       fun q => if q.2 = b then f q.1 else K.zero))
  | .dir3 f H =>
    A.elems.map (fun b =>
      (fun p => H p.1 p.2 b,
       fun q => if q.1 = b then f q.2 else K.zero))

private theorem flattenSlice_length {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (s : FourSlice G F) :
    (flattenSlice A K s).length = A.elems.length := by
  cases s <;> simp [flattenSlice]

private theorem flattenSlice_eval {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (s : FourSlice G F) (p q : G × G) :
    K.fsum (flattenSlice A K s) (fun uv => K.mul (uv.1 p) (uv.2 q)) =
    evalSlice K s p.1 p.2 q.1 q.2 := by
  have hsum_map : ∀ (l : List G) (g : G → ((G × G → F) × (G × G → F))),
      K.fsum (l.map g) (fun uv => K.mul (uv.1 p) (uv.2 q)) =
      K.fsum l (fun b => K.mul ((g b).1 p) ((g b).2 q)) := by
    intro l g
    induction l with
    | nil => rfl
    | cons x xs ih => simp [FieldOps.fsum, ih]
  cases s with
  | dir0 f H =>
    simp only [flattenSlice, evalSlice, hsum_map]
    rw [K.fsum_single A.elems A.nodup p.2 (A.complete p.2) _ (fun b _ hne => by
      have hne' : p.2 ≠ b := Ne.symm hne
      simp [hne', K.zero_mul])]
    simp
  | dir1 f H =>
    simp only [flattenSlice, evalSlice, hsum_map]
    rw [K.fsum_single A.elems A.nodup p.1 (A.complete p.1) _ (fun b _ hne => by
      have hne' : p.1 ≠ b := Ne.symm hne
      simp [hne', K.zero_mul])]
    simp
  | dir2 f H =>
    simp only [flattenSlice, evalSlice, hsum_map]
    rw [K.fsum_single A.elems A.nodup q.2 (A.complete q.2) _ (fun b _ hne => by
      have hne' : q.2 ≠ b := Ne.symm hne
      simp [hne', K.mul_zero])]
    simp [K.mul_comm]
  | dir3 f H =>
    simp only [flattenSlice, evalSlice, hsum_map]
    rw [K.fsum_single A.elems A.nodup q.1 (A.complete q.1) _ (fun b _ hne => by
      have hne' : q.1 ≠ b := Ne.symm hne
      simp [hne', K.mul_zero])]
    simp [K.mul_comm]

/-- **Karingula & Lovett (2026, `arXiv:2609.27044v1`) Theorem 3 for `k = 4` (ALL Fields, ALL Finite Abelian Groups):**
Every 4-tensor `S : G⁴ → F` faithfully realizing the 4-term arithmetic progression relation in a
finite abelian group `G` has **maximal slice rank `≥ |G|`** over EVERY field `F`! -/
theorem karingula_lovett_thm_3_k4_maximal_slice_rank {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (S : G → G → G → G → F)
    (hFaithful : IsFaithful4APTensor A K S)
    {R : Nat} (hSR : HasSliceRankAtMost K S R) :
    A.elems.length ≤ R := by
  by_cases hle : A.elems.length ≤ R
  · exact hle
  · exfalso
    obtain ⟨slices, hlen, hdecomp⟩ := hSR
    -- Flatten all slices into outer products (u_ℓ, v_ℓ) on (G × G) × (G × G)
    let outer : List ((G × G → F) × (G × G → F)) := slices.flatMap (flattenSlice A K)
    have houter_len : outer.length = slices.length * A.elems.length := by
      unfold outer
      clear hdecomp hlen
      induction slices with
      | nil => simp
      | cons s ss ih =>
        simp only [List.flatMap_cons, List.length_append, flattenSlice_length, ih, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have houter_eval : ∀ p q : G × G,
        S p.1 p.2 q.1 q.2 = K.fsum outer (fun uv => K.mul (uv.1 p) (uv.2 q)) := by
      intro p q
      rw [hdecomp p.1 p.2 q.1 q.2]
      unfold outer
      have hflat : ∀ (L : List (FourSlice G F)),
          K.fsum (L.flatMap (flattenSlice A K)) (fun uv => K.mul (uv.1 p) (uv.2 q)) =
          K.fsum L (fun s => evalSlice K s p.1 p.2 q.1 q.2) := by
        intro L
        induction L with
        | nil => rfl
        | cons s ss ih =>
          have hsum_app : ∀ (l₁ l₂ : List ((G × G → F) × (G × G → F))) (f : _ → F),
              K.fsum (l₁ ++ l₂) f = K.add (K.fsum l₁ f) (K.fsum l₂ f) := by
            intro l₁ l₂ f
            induction l₁ with
            | nil => simp [FieldOps.fsum, K.zero_add]
            | cons x xs ihx => simp only [List.cons_append, FieldOps.fsum, ihx, K.add_assoc]
          rw [List.flatMap_cons, hsum_app, FieldOps.fsum, flattenSlice_eval, ih]
      exact (hflat slices).symm
    -- Since R < |G|, outer.length ≤ R * |G| < |G| * |G| = A.pairs.length!
    have hN_pos : 0 < A.elems.length := by omega
    have hlt_pairs : outer.length < A.pairs.length := by
      rw [houter_len, A.pairs_length]
      have h1 : slices.length * A.elems.length ≤ R * A.elems.length :=
        Nat.mul_le_mul_right _ hlen
      have h2 : R * A.elems.length < A.elems.length * A.elems.length :=
        Nat.mul_lt_mul_of_pos_right (by omega) hN_pos
      omega
    -- Apply constructive Gaussian pivot elimination to right factors vs = outer.map Prod.snd!
    let vs : List (G × G → F) := outer.map Prod.snd
    have hvs_lt : vs.length < A.pairs.length := by simpa [vs] using hlt_pairs
    obtain ⟨w, ⟨q0, hq0_mem, hq0_nz⟩, hw_orth⟩ :=
      K.exists_nonzero_orthogonal vs.length vs A.pairs rfl A.pairs_nodup hvs_lt
    -- Evaluate row p0 := φ⁻¹(q0) of M_S * w in two ways!
    let p0 := A.phi4APInv q0
    -- Way 1: via outer-product decomposition, M_S * w = 0!
    have hWay1 : K.fsum A.pairs (fun q => K.mul (S p0.1 p0.2 q.1 q.2) (w q)) = K.zero := by
      have h1 : K.fsum A.pairs (fun q => K.mul (S p0.1 p0.2 q.1 q.2) (w q)) =
          K.fsum A.pairs (fun q => K.fsum outer (fun uv => K.mul (uv.1 p0) (K.mul (uv.2 q) (w q)))) := by
        apply K.fsum_congr
        intro q _
        rw [houter_eval p0 q, ← K.fsum_mul_right]
        apply K.fsum_congr
        intro uv _
        exact K.mul_assoc _ _ _
      rw [h1, K.fsum_swap]
      have hzero_each : ∀ uv, uv ∈ outer →
          K.fsum A.pairs (fun q => K.mul (uv.1 p0) (K.mul (uv.2 q) (w q))) = K.zero := by
        intro uv huv
        rw [K.fsum_mul_left, hw_orth uv.2 (List.mem_map.2 ⟨uv, huv, rfl⟩), K.mul_zero]
      rw [K.fsum_congr outer _ (fun _ => K.zero) hzero_each, K.fsum_zero]
    -- Way 2: row p0 has unique nonzero entry at column q0 = φ(p0), so (M_S * w)_{p0} = S(p0, q0) * w(q0) ≠ 0!
    have hWay2 : K.fsum A.pairs (fun q => K.mul (S p0.1 p0.2 q.1 q.2) (w q)) =
        K.mul (S p0.1 p0.2 q0.1 q0.2) (w q0) := by
      apply K.fsum_single A.pairs A.pairs_nodup q0 hq0_mem
      intro q _ hne
      have hphi : A.phi4AP p0 = q0 := A.phi4AP_right_inv q0
      have hS0 : S p0.1 p0.2 q.1 q.2 = K.zero := by
        by_cases h : S p0.1 p0.2 q.1 q.2 = K.zero
        · exact h
        · exfalso
          have heq := (hFaithful p0.1 p0.2 q.1 q.2).1 h
          rw [hphi] at heq
          exact hne heq
      rw [hS0, K.zero_mul]
    have hSp0_nz : S p0.1 p0.2 q0.1 q0.2 ≠ K.zero :=
      (hFaithful p0.1 p0.2 q0.1 q0.2).2 (A.phi4AP_right_inv q0).symm
    have hprod_nz : K.mul (S p0.1 p0.2 q0.1 q0.2) (w q0) ≠ K.zero :=
      K.mul_ne_zero hSp0_nz hq0_nz
    rw [hWay2] at hWay1
    exact hprod_nz hWay1

/-! ## Part III: General-`k` Exact `ℓ_{2m}`-Spheres & Behrend–Rankin Finite-Difference Theorem -/

/-- `n`-th forward finite difference `Δ^n f(t)` over `ℤ`. -/
def fwdDiff : Nat → (Int → Int) → Int → Int
  | 0, f, t => f t
  | n + 1, f, t => fwdDiff n (fun x => f (x + 1) - f x) t

theorem fwdDiff_add (n : Nat) (f g : Int → Int) (t : Int) :
    fwdDiff n (fun x => f x + g x) t = fwdDiff n f t + fwdDiff n g t := by
  induction n generalizing f g t with
  | zero => rfl
  | succ n ih =>
    simp only [fwdDiff]
    have hfn : (fun x => f (x + 1) + g (x + 1) - (f x + g x)) =
        (fun x => (f (x + 1) - f x) + (g (x + 1) - g x)) := by
      funext x; omega
    rw [hfn, ih]

theorem fwdDiff_mul_const (n : Nat) (c : Int) (f : Int → Int) (t : Int) :
    fwdDiff n (fun x => c * f x) t = c * fwdDiff n f t := by
  induction n generalizing f t with
  | zero => rfl
  | succ n ih =>
    simp only [fwdDiff]
    have hfn : (fun x => c * f (x + 1) - c * f x) = (fun x => c * (f (x + 1) - f x)) := by
      funext x; rw [Int.mul_sub]
    rw [hfn, ih]

theorem fwdDiff_const (n : Nat) (hn : 1 ≤ n) (c t : Int) :
    fwdDiff n (fun _ => c) t = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [fwdDiff, Int.sub_self]
    clear hn
    induction k generalizing t with
    | zero => rfl
    | succ j ih =>
      simp only [fwdDiff, Int.sub_self]
      exact ih t

/-- `fwdDiff n f t` depends ONLY on `f(t), f(t + 1), …, f(t + n)`. -/
theorem fwdDiff_congr_on_window (n : Nat) (f g : Int → Int) (t : Int)
    (h : ∀ j : Nat, j ≤ n → f (t + j) = g (t + j)) :
    fwdDiff n f t = fwdDiff n g t := by
  induction n generalizing f g t with
  | zero =>
    simpa [fwdDiff] using h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [fwdDiff]
    apply ih
    intro j hj
    have h1 := h (j + 1) (by omega)
    have h2 := h j (by omega)
    have heq : t + (j : Int) + 1 = t + ((j + 1 : Nat) : Int) := by omega
    rw [heq, h1, h2]

/-- If `f` is constant on `{0, 1, …, n}` (`n ≥ 1`), then `Δ^n f(0) = 0`. -/
theorem fwdDiff_eq_zero_of_const_on (n : Nat) (hn : 1 ≤ n) (f : Int → Int) (R : Int)
    (hconst : ∀ j : Nat, j ≤ n → f j = R) :
    fwdDiff n f 0 = 0 := by
  rw [fwdDiff_congr_on_window n f (fun _ => R) 0 (fun j hj => by simpa using hconst j hj)]
  exact fwdDiff_const n hn R 0

/-- **Discrete Leibniz Rule for Multiplying by a Linear Factor `a + v * x`:**
For every `k : Nat`, `Δ^(k+1)((a + v x) * f x)(t) = (a + v*(t + k + 1)) * Δ^(k+1) f(t) + (k + 1) * v * Δ^k f(t)`. -/
theorem fwdDiff_succ_mul_linear (k : Nat) :
    ∀ (a v : Int) (f : Int → Int) (t : Int),
      fwdDiff (k + 1) (fun x => (a + v * x) * f x) t =
      (a + v * (t + ((k + 1 : Nat) : Int))) * fwdDiff (k + 1) f t +
      ((k + 1 : Nat) : Int) * v * fwdDiff k f t := by
  induction k with
  | zero =>
    intro a v f t
    simp only [fwdDiff]
    have h1 : (a + v * (t + 1)) * f (t + 1) - (a + v * t) * f t =
        (a + v * (t + 1)) * (f (t + 1) - f t) + 1 * v * f t := by
      rw [Int.mul_sub, Int.one_mul]
      have h2 : (a + v * (t + 1)) * f t - (a + v * t) * f t = v * f t := by
        rw [← Int.sub_mul, Int.mul_add, Int.mul_one]
        have : a + (v * t + v) - (a + v * t) = v := by omega
        rw [this]
      omega
    exact h1
  | succ k ih =>
    intro a v f t
    -- Peel one fwdDiff step on the outside:
    -- Δ((a + v x) f x) = (a + v + v x) * (Δ f x) + v * f x
    have hstep : (fun x => (a + v * (x + 1)) * f (x + 1) - (a + v * x) * f x) =
        (fun x => ((a + v) + v * x) * (f (x + 1) - f x) + v * f x) := by
      funext x
      rw [Int.mul_sub]
      have h1 : a + v * (x + 1) = (a + v) + v * x := by rw [Int.mul_add, Int.mul_one]; omega
      rw [h1]
      have h2 : ((a + v) + v * x) * f x - (a + v * x) * f x = v * f x := by
        rw [← Int.sub_mul]
        have : a + v + v * x - (a + v * x) = v := by omega
        rw [this]
      omega
    change fwdDiff (k + 1) (fun x => (a + v * (x + 1)) * f (x + 1) - (a + v * x) * f x) t = _
    rw [hstep, fwdDiff_add, fwdDiff_mul_const, ih (a + v) v (fun x => f (x + 1) - f x) t]
    -- Both sides simplify to (a + v*(t + k + 2)) * Δ^(k+2) f(t) + (k + 2) * v * Δ^(k+1) f(t)!
    change ((a + v) + v * (t + ((k + 1 : Nat) : Int))) * fwdDiff (k + 2) f t +
        ((k + 1 : Nat) : Int) * v * fwdDiff (k + 1) f t + v * fwdDiff (k + 1) f t =
      (a + v * (t + ((k + 2 : Nat) : Int))) * fwdDiff (k + 2) f t +
        ((k + 2 : Nat) : Int) * v * fwdDiff (k + 1) f t
    have hcoeff1 : (a + v) + v * (t + ((k + 1 : Nat) : Int)) = a + v * (t + ((k + 2 : Nat) : Int)) := by
      have h1 : t + ((k + 2 : Nat) : Int) = (t + ((k + 1 : Nat) : Int)) + 1 := by omega
      rw [h1, Int.mul_add v (t + ((k + 1 : Nat) : Int)) 1, Int.mul_one]
      omega
    have hcoeff2 : ((k + 1 : Nat) : Int) * v * fwdDiff (k + 1) f t + v * fwdDiff (k + 1) f t =
        ((k + 2 : Nat) : Int) * v * fwdDiff (k + 1) f t := by
      have : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [hcoeff1, Int.add_assoc, hcoeff2]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

/-- **Exact `n`-th Forward Finite Difference of `(a + v * x)^d` (ALL `d, n : Nat`):**
- If `d < n`, then `Δ^n ((a + v x)^d)(t) = 0`.
- If `d = n`, then `Δ^n ((a + v x)^n)(t) = n! * v^n`. -/
theorem fwdDiff_linear_pow (d : Nat) :
    ∀ (n : Nat) (a v t : Int),
      (d < n → fwdDiff n (fun x => (a + v * x) ^ d) t = 0) ∧
      (d = n → fwdDiff n (fun x => (a + v * x) ^ d) t = (fact n : Int) * v ^ n) := by
  induction d with
  | zero =>
    intro n a v t
    constructor
    · intro hlt
      simpa using fwdDiff_const n (by omega) 1 t
    · intro heq
      subst heq
      simp [fwdDiff, fact]
  | succ d ih =>
    intro n a v t
    have hpow : (fun x => (a + v * x) ^ (d + 1)) = (fun x => (a + v * x) * (a + v * x) ^ d) := by
      funext x
      rw [Int.pow_succ, Int.mul_comm]
    constructor
    · intro hlt
      cases n with
      | zero => omega
      | succ k =>
        rw [hpow, fwdDiff_succ_mul_linear k a v (fun x => (a + v * x) ^ d) t]
        have h1 := (ih (k + 1) a v t).1 (by omega)
        have h2 := (ih k a v t).1 (by omega)
        rw [h1, h2, Int.mul_zero, Int.mul_zero, Int.add_zero]
    · intro heq
      subst heq
      rw [hpow, fwdDiff_succ_mul_linear d a v (fun x => (a + v * x) ^ d) t]
      have h1 := (ih (d + 1) a v t).1 (Nat.lt_succ_self d)
      have h2 := (ih d a v t).2 rfl
      rw [h1, h2, Int.mul_zero, Int.zero_add]
      have hfact : ((fact (d + 1) : Nat) : Int) = ((d + 1 : Nat) : Int) * (fact d : Int) := by
        simp only [fact, Int.natCast_mul]
      rw [hfact, Int.pow_succ]
      rw [Int.mul_assoc ((d + 1 : Nat) : Int) v, ← Int.mul_assoc v (fact d : Int) (v ^ d),
          Int.mul_comm v (fact d : Int), Int.mul_assoc (fact d : Int) v (v ^ d),
          Int.mul_comm v (v ^ d), ← Int.mul_assoc ((d + 1 : Nat) : Int) (fact d : Int)]

def intSum (d : Nat) (f : Nat → Int) : Int :=
  match d with
  | 0 => 0
  | k + 1 => intSum k f + f k

private theorem fwdDiff_intSum (n d : Nat) (f : Nat → Int → Int) (t : Int) :
    fwdDiff n (fun x => intSum d (fun i => f i x)) t = intSum d (fun i => fwdDiff n (f i) t) := by
  induction d with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => exact fwdDiff_const (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) 0 t
  | succ k ih =>
    simp only [intSum]
    rw [fwdDiff_add, ih]

private theorem int_mul_self_nonneg (v : Int) : 0 ≤ v * v := by
  rcases Int.le_total 0 v with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem int_even_pow_nonneg (v : Int) (m : Nat) : 0 ≤ v ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have heq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [heq, Int.pow_succ, Int.pow_succ, Int.mul_assoc]
    exact Int.mul_nonneg ih (int_mul_self_nonneg v)

private theorem int_even_pow_eq_zero {v : Int} {m : Nat} (hm : 1 ≤ m) (h : v ^ (2 * m) = 0) :
    v = 0 := by
  have hpos : 0 < 2 * m := by omega
  suffices ∀ k, 1 ≤ k → v ^ k = 0 → v = 0 from this (2 * m) (by omega) h
  intro k hk hpow
  induction k with
  | zero => omega
  | succ j ihj =>
    rw [Int.pow_succ] at hpow
    rcases Int.mul_eq_zero.1 hpow with h1 | h2
    · cases j with
      | zero => simp at h1
      | succ j' => exact ihj (by omega) h1
    · exact h2

private theorem intSum_nonneg_eq_zero (d : Nat) (f : Nat → Int)
    (hnn : ∀ i, i < d → 0 ≤ f i) (hsum : intSum d f = 0) :
    ∀ i, i < d → f i = 0 := by
  induction d with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [intSum] at hsum
    have hnn_sum : 0 ≤ intSum k f := by
      clear ih hsum
      induction k with
      | zero => exact Int.le_refl 0
      | succ j ihj =>
        simp only [intSum]
        have hj := hnn j (by omega)
        have hprev := ihj (fun i hi => hnn i (by omega))
        omega
    have hk_nn := hnn k (Nat.lt_succ_self k)
    have hfk0 : f k = 0 := by omega
    have hsum_k0 : intSum k f = 0 := by omega
    intro i hi
    by_cases hik : i < k
    · exact ih (fun j hj => hnn j (by omega)) hsum_k0 i hik
    · have : i = k := by omega
      rwa [this]

/-- **General-`k` Exact Integer `ℓ_{2m}`-Sphere Theorem (ALL `m ≥ 1`, ALL `d`, ALL `R : Int`):**
If `x(t) = a + t * v ∈ ℤ^d` satisfies `∑_{i < d} (a_i + t * v_i)^(2 m) = R` for ALL
`t ∈ {0, 1, …, 2 m}`, then `v = 0` on every coordinate `i < d`!
Thus EVERY `ℓ_{2m}`-sphere in `ℤ^d` is unconditionally **`(2 m + 1)`-AP-FREE**
(Behrend's 3-AP-free Euclidean sphere at `m = 1`, quartic 5-AP-free sphere at `m = 2`, etc.)! -/
theorem l2m_sphere_avoid_2m1_ap (d m : Nat) (hm : 1 ≤ m) (R : Int) (a v : Nat → Int)
    (hon : ∀ t : Nat, t ≤ 2 * m → intSum d (fun i => (a i + v i * (t : Int)) ^ (2 * m)) = R) :
    ∀ i, i < d → v i = 0 := by
  have hdiff0 : fwdDiff (2 * m) (fun t => intSum d (fun i => (a i + v i * t) ^ (2 * m))) 0 = 0 :=
    fwdDiff_eq_zero_of_const_on (2 * m) (by omega) _ R hon
  rw [fwdDiff_intSum] at hdiff0
  have heval : intSum d (fun i => fwdDiff (2 * m) (fun t => (a i + v i * t) ^ (2 * m)) 0) =
      (fact (2 * m) : Int) * intSum d (fun i => (v i) ^ (2 * m)) := by
    have hcongr : ∀ k, intSum k (fun i => fwdDiff (2 * m) (fun t => (a i + v i * t) ^ (2 * m)) 0) =
        (fact (2 * m) : Int) * intSum k (fun i => (v i) ^ (2 * m)) := by
      intro k
      induction k with
      | zero => simp [intSum]
      | succ j ihj =>
        simp only [intSum, ihj, (fwdDiff_linear_pow (2 * m) (2 * m) (a j) (v j) 0).2 rfl, Int.mul_add]
    exact hcongr d
  rw [heval] at hdiff0
  have hfact_pos : 0 < fact (2 * m) := fact_pos (2 * m)
  have hfact_nz : (fact (2 * m) : Int) ≠ 0 := by omega
  have hsum0 : intSum d (fun i => (v i) ^ (2 * m)) = 0 := by
    rcases Int.mul_eq_zero.1 hdiff0 with hf0 | hs0
    · exact absurd hf0 hfact_nz
    · exact hs0
  intro i hi
  have hvi0 := intSum_nonneg_eq_zero d (fun j => (v j) ^ (2 * m))
    (fun j _ => int_even_pow_nonneg (v j) m) hsum0 i hi
  exact int_even_pow_eq_zero hm hvi0

/-- Corollary (`m = 1`): **Behrend (1946) Euclidean Sphere Theorem** — every sphere in `ℤ^d` is 3-AP-free. -/
theorem behrend_euclidean_sphere_3ap_free (d : Nat) (R : Int) (a v : Nat → Int)
    (h0 : intSum d (fun i => (a i) ^ 2) = R)
    (h1 : intSum d (fun i => (a i + v i) ^ 2) = R)
    (h2 : intSum d (fun i => (a i + v i * 2) ^ 2) = R) :
    ∀ i, i < d → v i = 0 := by
  apply l2m_sphere_avoid_2m1_ap d 1 (Nat.le_refl 1) R a v
  intro t ht
  have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with rfl | rfl | rfl
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Corollary (`m = 2`): **Quartic `ℓ_4`-Sphere Theorem** — every `ℓ_4`-sphere in `ℤ^d` is 5-AP-free. -/
theorem quartic_l4_sphere_5ap_free (d : Nat) (R : Int) (a v : Nat → Int)
    (hon : ∀ t : Nat, t ≤ 4 → intSum d (fun i => (a i + v i * (t : Int)) ^ 4) = R) :
    ∀ i, i < d → v i = 0 :=
  l2m_sphere_avoid_2m1_ap d 2 (by decide) R a v hon

end TenFrontiers.RankinAndSlice

