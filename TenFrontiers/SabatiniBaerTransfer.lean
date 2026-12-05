module

@[expose] public section
/-!
# Area 6: Sabatini (2026) Subgroup Density Monotonicity & Even-Order Baer Trick

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`) Lean 4.35.0
formalization of Lemmas 2.1, 3.2, and 3.3 of:

  Luca Sabatini, "Progression-free sets in class 2 and arbitrary finite groups",
  arXiv:2611.14464v1 (10 Nov 2026).

Main theorems:
1. `sabatini_lemma_2_1_subgroup_density`: For any finite group `G`, subgroup `H ≤ G`, and `k`-AP-free
   subset `A ⊆ G`, if every `k`-AP-free subset of `H` has size at most `rH`, then
   `A.length * H.length ≤ rH * G.elems.length` (i.e. `ρ_k(G) ≤ ρ_k(H)`).
2. `sabatini_baer_abelian`: For ANY (finite or infinite) class-2 nilpotent group `H`, on the
   characteristic subgroup `H₀ = H² Z(H)` (constructed via the quotient of pairs `(u, z)` with
   `z ∈ Z(H)` representing `u² z`), the Baer operation `a ⊕ b = a * b * β(a, b)⁻¹` with
   `β(u² z₁, v² z₂) = [u, v]²` defines an **abelian group** with identity `1`, inverse `a⁻¹`,
   and `m •_⊕ a = a^m`.
3. `sabatini_baer_k_ap_free_iff`: For every `k : Nat`, a subset `S ⊆ H₀` is `k`-AP-free in the
   non-abelian group `H` if and only if `S` is `k`-AP-free in the abelian group `(H₀, ⊕)`.
4. `sabatini_class2_density_transfer`: For any finite class-2 nilpotent group `H`, if every
   `k`-AP-free subset of the abelian group `(H₀, ⊕)` has size at most `rAb`, then every
   `k`-AP-free subset `A ⊆ H` satisfies `A.length * H₀.length ≤ rAb * H.elems.length`.
-/

namespace TenFrontiers.Sabatini

/-! ## Part I: Abstract Groups & Subgroup Density Monotonicity (Lemma 2.1) -/

structure GroupOps (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

namespace GroupOps

variable {G : Type} (gr : GroupOps G)

def pow (x : G) : Nat → G
  | 0 => gr.one
  | n + 1 => gr.mul (pow x n) x

theorem mul_left_cancel {a b c : G} (h : gr.mul a b = gr.mul a c) : b = c := by
  have h1 := congrArg (gr.mul (gr.inv a)) h
  rw [← gr.mul_assoc, ← gr.mul_assoc, gr.inv_mul_cancel, gr.one_mul, gr.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : gr.mul b a = gr.mul c a) : b = c := by
  have h1 := congrArg (fun x => gr.mul x (gr.inv a)) h
  rw [gr.mul_assoc, gr.mul_assoc, gr.mul_inv_cancel, gr.mul_one, gr.mul_one] at h1
  exact h1

theorem inv_one : gr.inv gr.one = gr.one := by
  apply gr.mul_left_cancel (a := gr.one)
  rw [gr.mul_inv_cancel, gr.mul_one]

theorem inv_inv (a : G) : gr.inv (gr.inv a) = a := by
  apply gr.mul_left_cancel (a := gr.inv a)
  rw [gr.mul_inv_cancel, gr.inv_mul_cancel]

theorem inv_mul (a b : G) : gr.inv (gr.mul a b) = gr.mul (gr.inv b) (gr.inv a) := by
  apply gr.mul_left_cancel (a := gr.mul a b)
  rw [gr.mul_inv_cancel, gr.mul_assoc, ← gr.mul_assoc b (gr.inv b), gr.mul_inv_cancel,
      gr.one_mul, gr.mul_inv_cancel]

theorem pow_one (x : G) : gr.pow x 1 = x := by
  simp [pow, gr.one_mul]

theorem pow_comm_mul (x y : G) (hxy : gr.mul x y = gr.mul y x) (n : Nat) :
    gr.mul (gr.pow x n) y = gr.mul y (gr.pow x n) := by
  induction n with
  | zero => simp [pow, gr.one_mul, gr.mul_one]
  | succ n ih =>
    simp only [pow]
    rw [gr.mul_assoc, hxy, ← gr.mul_assoc, ih, gr.mul_assoc]

theorem pow_mul_of_comm (x y : G) (hxy : gr.mul x y = gr.mul y x) (n : Nat) :
    gr.pow (gr.mul x y) n = gr.mul (gr.pow x n) (gr.pow y n) := by
  induction n with
  | zero => simp [pow, gr.mul_one]
  | succ n ih =>
    simp only [pow, ih]
    rw [gr.mul_assoc, ← gr.mul_assoc (gr.pow y n) x y,
        gr.pow_comm_mul y x hxy.symm n,
        gr.mul_assoc x (gr.pow y n) y, ← gr.mul_assoc (gr.pow x n) x]

theorem pow_add (x : G) (m n : Nat) :
    gr.pow x (m + n) = gr.mul (gr.pow x m) (gr.pow x n) := by
  induction n with
  | zero => simp [pow, gr.mul_one]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [pow, ih, gr.mul_assoc]

/-- Predicate: `A` contains a distinct `k`-term right geometric progression `a, a d, …, a d^(k-1)`. -/
def HasDistinctKProg (k : Nat) (A : G → Prop) : Prop :=
  ∃ a d : G,
    (∀ i, i < k → A (gr.mul a (gr.pow d i))) ∧
    (∀ i j, i < k → j < k → i ≠ j → gr.mul a (gr.pow d i) ≠ gr.mul a (gr.pow d j))

/-- `A` is `k`-AP-free iff it contains no distinct `k`-term right progression. -/
def IsKAPFree (k : Nat) (A : G → Prop) : Prop :=
  ¬ gr.HasDistinctKProg k A

/-- Left translation preserves `k`-AP-freeness. -/
theorem isKAPFree_left_translate {k : Nat} {A : G → Prop} (hA : gr.IsKAPFree k A) (g : G) :
    gr.IsKAPFree k (fun x => A (gr.mul g x)) := by
  intro ⟨a, d, hmem, hdist⟩
  apply hA
  refine ⟨gr.mul g a, d, ?_, ?_⟩
  · intro i hi
    rw [gr.mul_assoc]
    exact hmem i hi
  · intro i j hi hj hij heq
    rw [gr.mul_assoc, gr.mul_assoc] at heq
    exact hdist i j hi hj hij (gr.mul_left_cancel heq)

end GroupOps

/-- Finite group with explicit duplicate-free carrier list. -/
structure FinGroup (G : Type) [DecidableEq G] extends GroupOps G where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems

/-! ### Helper list-summation lemmas for double counting (zero Mathlib) -/

private def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

private theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum, ih]
    omega

private theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = c * l.length := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, List.length_cons, ih]
    rw [Nat.mul_succ, Nat.add_comm]

private theorem listSum_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x, x ∈ l → f x ≤ g x) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem listSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    listSum l₁ (fun a => listSum l₂ (fun b => f a b)) =
    listSum l₂ (fun b => listSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [listSum]
    rw [listSum_const, Nat.zero_mul]
  | cons a as ih =>
    simp only [listSum, ih, listSum_add]

private theorem listSum_indicator_eq_filter_length {α : Type} (l : List α) (p : α → Bool) :
    listSum l (fun x => if p x then 1 else 0) = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum, List.filter_cons]
    cases p x <;> simp [ih, Nat.add_comm]

private theorem listSum_bijection {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : α → Nat) :
    listSum l₁ f = listSum l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).2 (List.mem_cons_self ..)
      contradiction
  | cons x xs ih =>
    have hx2 : x ∈ l₂ := (hmem x).1 (List.mem_cons_self ..)
    have hnd_x : x ∉ xs := (List.nodup_cons.1 h1).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.1 h1).2
    -- Split l₂ around x
    have hsplit : ∃ u v, l₂ = u ++ x :: v := List.append_of_mem hx2
    rcases hsplit with ⟨u, v, rfl⟩
    have hsum_app : ∀ (a b : List α), listSum (a ++ b) f = listSum a f + listSum b f := by
      intro a b
      induction a with
      | nil => simp [listSum]
      | cons z zs ihz => simp only [List.cons_append, listSum, ihz]; omega
    have hnd_uv : (u ++ v).Nodup := by
      have := h2
      rw [List.nodup_append] at this ⊢
      rcases this with ⟨hu, hxv, hdisj⟩
      have hxv' := List.nodup_cons.1 hxv
      refine ⟨hu, hxv'.2, ?_⟩
      intro a ha b hb
      exact hdisj a ha b (List.mem_cons_of_mem x hb)
    have hx_notin_uv : x ∉ u ++ v := by
      rw [List.nodup_append] at h2
      rcases h2 with ⟨_, hxv, hdisj⟩
      have hxv' := List.nodup_cons.1 hxv
      intro hmem_uv
      rw [List.mem_append] at hmem_uv
      cases hmem_uv with
      | inl hu => exact hdisj x hu x (List.mem_cons_self ..) rfl
      | inr hv => exact hxv'.1 hv
    have hmem_xs : ∀ y, y ∈ xs ↔ y ∈ u ++ v := by
      intro y
      constructor
      · intro hy
        have hy_ne : y ≠ x := fun heq => hnd_x (heq ▸ hy)
        have hy2 := (hmem y).1 (List.mem_cons_of_mem x hy)
        rw [List.mem_append, List.mem_cons] at hy2
        rw [List.mem_append]
        rcases hy2 with hu | rfl | hv
        · exact Or.inl hu
        · exact absurd rfl hy_ne
        · exact Or.inr hv
      · intro hy
        have hy_ne : y ≠ x := fun heq => hx_notin_uv (heq ▸ hy)
        have hy2 : y ∈ u ++ x :: v := by
          rw [List.mem_append] at hy ⊢
          rcases hy with hu | hv
          · exact Or.inl hu
          · exact Or.inr (List.mem_cons_of_mem x hv)
        have hy1 := (hmem y).2 hy2
        rcases List.mem_cons.1 hy1 with rfl | hxs
        · exact absurd rfl hy_ne
        · exact hxs
    have ih_eq := ih (u ++ v) hnd_xs hnd_uv hmem_xs
    simp only [listSum]
    rw [hsum_app u (x :: v), listSum, ih_eq, hsum_app u v]
    omega

private theorem list_map_nodup_of_inj {α β : Type} (l : List α) (f : α → β)
    (hnd : l.Nodup) (hinj : ∀ a b, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have h := List.nodup_cons.1 hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    exact h.1 (hinj y x heq ▸ hy)

private theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

private theorem listSum_congr {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, f x = g x) :
    listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listSum, h x, ih]

/-- **Sabatini (2026, arXiv:2611.14464v1) Lemma 2.1 (Subgroup Density Monotonicity):**
For any finite group `G`, any duplicate-free subset `H` of `G` (in particular any subgroup), and any
duplicate-free `k`-AP-free subset `A ⊆ G`: if every duplicate-free `k`-AP-free subset `B ⊆ H` has
`|B| ≤ rH`, then `|A| * |H| ≤ rH * |G|`, i.e., `ρ_k(G) ≤ ρ_k(H)`. -/
theorem sabatini_lemma_2_1_subgroup_density {G : Type} [DecidableEq G]
    (gr : FinGroup G) (k rH : Nat) (H A : List G)
    (hH_nd : H.Nodup) (hA_nd : A.Nodup)
    (hA_free : gr.toGroupOps.IsKAPFree k (fun x => x ∈ A))
    (hH_bound : ∀ B : List G, B.Nodup → (∀ x, x ∈ B → x ∈ H) →
      gr.toGroupOps.IsKAPFree k (fun x => x ∈ B) → B.length ≤ rH) :
    A.length * H.length ≤ rH * gr.elems.length := by
  let ind : G → G → Nat := fun g h => if decide (gr.mul g h ∈ A) then 1 else 0
  have hLHS : listSum H (fun h => listSum gr.elems (fun g => ind g h)) = A.length * H.length := by
    have hinner : ∀ h : G, listSum gr.elems (fun g => ind g h) = A.length := by
      intro h
      let mapped := gr.elems.map (fun g => gr.mul g h)
      have hnd_m : mapped.Nodup :=
        list_map_nodup_of_inj gr.elems _ gr.nodup (fun _ _ heq => gr.toGroupOps.mul_right_cancel heq)
      have hmem_m : ∀ x, x ∈ mapped ↔ x ∈ gr.elems := by
        intro x
        constructor
        · intro _; exact gr.complete x
        · intro _
          rw [List.mem_map]
          refine ⟨gr.mul x (gr.inv h), gr.complete _, ?_⟩
          rw [gr.mul_assoc, gr.inv_mul_cancel, gr.mul_one]
      have h1 : listSum gr.elems (fun g => ind g h) =
          listSum mapped (fun x => if decide (x ∈ A) then 1 else 0) := by
        rw [listSum_map]
      rw [h1, listSum_bijection mapped gr.elems hnd_m gr.nodup hmem_m]
      rw [listSum_indicator_eq_filter_length]
      have hfilt_nd : (gr.elems.filter (fun x => decide (x ∈ A))).Nodup :=
        gr.nodup.filter _
      have hfilt_mem : ∀ x, x ∈ gr.elems.filter (fun y => decide (y ∈ A)) ↔ x ∈ A := by
        intro x
        simp [gr.complete x]
      have hlen_eq : listSum (gr.elems.filter (fun y => decide (y ∈ A))) (fun _ => 1) =
          listSum A (fun _ => 1) :=
        listSum_bijection _ _ hfilt_nd hA_nd hfilt_mem (fun _ => 1)
      rw [listSum_const, listSum_const, Nat.one_mul, Nat.one_mul] at hlen_eq
      exact hlen_eq
    rw [listSum_congr H _ (fun _ => A.length) hinner, listSum_const]
  have hRHS : listSum gr.elems (fun g => listSum H (fun h => ind g h)) ≤ rH * gr.elems.length := by
    have hbound_g : ∀ g, g ∈ gr.elems → listSum H (fun h => ind g h) ≤ rH := by
      intro g _
      let Bg := H.filter (fun h => decide (gr.mul g h ∈ A))
      have hBg_len : listSum H (fun h => ind g h) = Bg.length :=
        listSum_indicator_eq_filter_length H (fun h => decide (gr.mul g h ∈ A))
      rw [hBg_len]
      apply hH_bound Bg (hH_nd.filter _)
      · intro x hx
        exact (List.mem_filter.1 hx).1
      · intro ⟨a, d, hmem, hdist⟩
        apply gr.toGroupOps.isKAPFree_left_translate hA_free g
        refine ⟨a, d, ?_, hdist⟩
        intro i hi
        have hmi := List.mem_filter.1 (hmem i hi)
        exact of_decide_eq_true hmi.2
    have hle := listSum_le gr.elems _ (fun _ => rH) hbound_g
    rw [listSum_const] at hle
    exact hle
  rw [← hLHS, listSum_swap]
  exact hRHS

/-! ## Part II: Generalized Even-Order Baer Trick for Class-2 Nilpotent Groups (Lemmas 3.2 & 3.3) -/

/-- A nilpotent group of class at most 2: every commutator `[a, b] = a⁻¹ b⁻¹ a b` is central. -/
structure Class2Group (H : Type) extends GroupOps H where
  comm_central : ∀ a b x : H,
    mul (mul (mul (inv a) (inv b)) (mul a b)) x =
    mul x (mul (mul (inv a) (inv b)) (mul a b))

namespace Class2Group

variable {H : Type} (G : Class2Group H)

/-- Group commutator `[a, b] := a⁻¹ b⁻¹ a b`. -/
def comm (a b : H) : H :=
  G.mul (G.mul (G.inv a) (G.inv b)) (G.mul a b)

/-- Centrality predicate `z ∈ Z(H)`. -/
def IsCentral (z : H) : Prop :=
  ∀ x : H, G.mul z x = G.mul x z

theorem comm_isCentral (a b : H) : G.IsCentral (G.comm a b) :=
  G.comm_central a b

theorem central_one : G.IsCentral G.one := by
  intro x; rw [G.one_mul, G.mul_one]

theorem central_mul {z₁ z₂ : H} (h1 : G.IsCentral z₁) (h2 : G.IsCentral z₂) :
    G.IsCentral (G.mul z₁ z₂) := by
  intro x
  rw [G.mul_assoc, h2 x, ← G.mul_assoc, h1 x, G.mul_assoc]

theorem central_inv {z : H} (hz : G.IsCentral z) : G.IsCentral (G.inv z) := by
  intro x
  apply G.toGroupOps.mul_left_cancel (a := z)
  rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
  rw [← G.mul_assoc, hz x, G.mul_assoc, G.mul_inv_cancel, G.mul_one]

/-- Fundamental swap identity: `b * a * [a, b] = a * b`. -/
theorem mul_comm_swap (a b : H) : G.mul (G.mul b a) (G.comm a b) = G.mul a b := by
  simp only [comm]
  rw [← G.mul_assoc, G.mul_assoc b a (G.mul (G.inv a) (G.inv b)),
      ← G.mul_assoc a (G.inv a) (G.inv b), G.mul_inv_cancel, G.one_mul,
      G.mul_inv_cancel, G.one_mul]

/-- Fundamental swap identity: `a * b = b * a * [a, b]`. -/
theorem swap_mul (a b : H) : G.mul a b = G.mul (G.mul b a) (G.comm a b) :=
  (G.mul_comm_swap a b).symm

theorem comm_self (a : H) : G.comm a a = G.one := by
  apply G.toGroupOps.mul_left_cancel (a := G.mul a a)
  rw [G.mul_comm_swap, G.mul_one]

theorem comm_inv_eq_swap (a b : H) : G.inv (G.comm a b) = G.comm b a := by
  apply G.toGroupOps.mul_left_cancel (a := G.comm a b)
  rw [G.mul_inv_cancel]
  apply G.toGroupOps.mul_left_cancel (a := G.mul a b)
  rw [G.mul_one]
  have h1 : G.mul (G.mul a b) (G.comm b a) = G.mul b a := G.mul_comm_swap b a
  have h2 : G.mul (G.mul b a) (G.comm a b) = G.mul a b := G.mul_comm_swap a b
  rw [← G.mul_assoc, G.mul_assoc (G.mul a b) (G.comm a b) (G.comm b a),
      G.comm_isCentral a b (G.comm b a), ← G.mul_assoc, h1, h2]

theorem comm_central_left {z : H} (hz : G.IsCentral z) (b : H) : G.comm z b = G.one := by
  apply G.toGroupOps.mul_left_cancel (a := G.mul b z)
  rw [G.mul_comm_swap, G.mul_one, hz b]

theorem comm_central_right (a : H) {z : H} (hz : G.IsCentral z) : G.comm a z = G.one := by
  have := G.comm_central_left hz a
  rw [← G.comm_inv_eq_swap a z] at this
  have h2 := congrArg G.inv this
  rw [G.toGroupOps.inv_inv, G.toGroupOps.inv_one] at h2
  exact h2

/-- Bilinearity in the left argument: `[a * b, c] = [a, c] * [b, c]`. -/
theorem comm_mul_left (a b c : H) : G.comm (G.mul a b) c = G.mul (G.comm a c) (G.comm b c) := by
  apply G.toGroupOps.mul_left_cancel (a := G.mul c (G.mul a b))
  rw [G.mul_comm_swap]
  rw [← G.mul_assoc, ← G.mul_assoc c a b]
  rw [G.mul_assoc (G.mul c a) b (G.comm a c), ← G.comm_isCentral a c b,
      ← G.mul_assoc (G.mul c a) (G.comm a c) b, G.mul_comm_swap a c]
  rw [G.mul_assoc a c b, G.mul_assoc a (G.mul c b) (G.comm b c), G.mul_comm_swap b c,
      ← G.mul_assoc]

/-- Bilinearity in the right argument: `[a, b * c] = [a, b] * [a, c]`. -/
theorem comm_mul_right (a b c : H) : G.comm a (G.mul b c) = G.mul (G.comm a b) (G.comm a c) := by
  have h1 := G.comm_mul_left b c a
  have h2 := congrArg G.inv h1
  rw [G.comm_inv_eq_swap, G.toGroupOps.inv_mul, G.comm_inv_eq_swap, G.comm_inv_eq_swap,
      G.comm_isCentral a c (G.comm a b)] at h2
  exact h2

theorem comm_inv_left (a b : H) : G.comm (G.inv a) b = G.inv (G.comm a b) := by
  apply G.toGroupOps.mul_left_cancel (a := G.comm a b)
  rw [G.mul_inv_cancel, ← G.comm_mul_left, G.mul_inv_cancel, G.comm_central_left G.central_one]

theorem comm_inv_right (a b : H) : G.comm a (G.inv b) = G.inv (G.comm a b) := by
  apply G.toGroupOps.mul_left_cancel (a := G.comm a b)
  rw [G.mul_inv_cancel, ← G.comm_mul_right, G.mul_inv_cancel, G.comm_central_right _ G.central_one]

theorem comm_sq_left (u v : H) : G.comm (G.mul u u) v = G.mul (G.comm u v) (G.comm u v) :=
  G.comm_mul_left u u v

theorem comm_sq_right (u v : H) : G.comm u (G.mul v v) = G.mul (G.comm u v) (G.comm u v) :=
  G.comm_mul_right u v v

/-- Representatives `(u, z)` of `H₀ = H² Z(H)` with `z ∈ Z(H)` evaluating to `u² z`. -/
structure H0Rep (G : Class2Group H) where
  u : H
  z : H
  hz : G.IsCentral z

def evalRep (r : H0Rep G) : H :=
  G.mul (G.mul r.u r.u) r.z

/-- Sabatini's key well-definedness identity: `[u, v]² = [u² z₁, v] = [u, v² z₂]`. -/
theorem comm_sq_eq_comm_eval_left (r : H0Rep G) (v : H) :
    G.mul (G.comm r.u v) (G.comm r.u v) = G.comm (G.evalRep r) v := by
  simp only [evalRep]
  rw [G.comm_mul_left, G.comm_central_left r.hz, G.mul_one, G.comm_sq_left]

theorem comm_sq_eq_comm_eval_right (u : H) (r : H0Rep G) :
    G.mul (G.comm u r.u) (G.comm u r.u) = G.comm u (G.evalRep r) := by
  simp only [evalRep]
  rw [G.comm_mul_right, G.comm_central_right _ r.hz, G.mul_one, G.comm_sq_right]

/-- Well-definedness of `β(u² z₁, v² z₂) = [u, v]²` (Sabatini Lemma 3.2). -/
theorem beta_well_defined (r₁ r₁' r₂ r₂' : H0Rep G)
    (h1 : G.evalRep r₁ = G.evalRep r₁') (h2 : G.evalRep r₂ = G.evalRep r₂') :
    G.mul (G.comm r₁.u r₂.u) (G.comm r₁.u r₂.u) =
    G.mul (G.comm r₁'.u r₂'.u) (G.comm r₁'.u r₂'.u) := by
  calc G.mul (G.comm r₁.u r₂.u) (G.comm r₁.u r₂.u)
      = G.comm (G.evalRep r₁) r₂.u := G.comm_sq_eq_comm_eval_left r₁ r₂.u
    _ = G.comm (G.evalRep r₁') r₂.u := by rw [h1]
    _ = G.mul (G.comm r₁'.u r₂.u) (G.comm r₁'.u r₂.u) := (G.comm_sq_eq_comm_eval_left r₁' r₂.u).symm
    _ = G.comm r₁'.u (G.evalRep r₂) := G.comm_sq_eq_comm_eval_right r₁'.u r₂
    _ = G.comm r₁'.u (G.evalRep r₂') := by rw [h2]
    _ = G.mul (G.comm r₁'.u r₂'.u) (G.comm r₁'.u r₂'.u) := (G.comm_sq_eq_comm_eval_right r₁'.u r₂').symm

/-- Equivalence on `H0Rep` by equality in `H`. -/
def h0Setoid : Setoid (H0Rep G) where
  r a b := G.evalRep a = G.evalRep b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The characteristic subgroup `H₀ = H² Z(H)` constructed strictly without `Classical.choice`. -/
def H0 : Type := Quotient G.h0Setoid

def mkH0 (u z : H) (hz : G.IsCentral z) : G.H0 :=
  Quotient.mk G.h0Setoid ⟨u, z, hz⟩

/-- Canonical injective embedding `H₀ ↪ H`. -/
def eval : G.H0 → H :=
  Quotient.lift G.evalRep (fun _ _ h => h)

theorem eval_inj {x y : G.H0} (h : G.eval x = G.eval y) : x = y := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      exact Quotient.sound h

/-- Sabatini's alternating bilinear central map `β : H₀ × H₀ → Z(H)` (`β(u² z₁, v² z₂) = [u, v]²`). -/
def beta : G.H0 → G.H0 → H :=
  Quotient.lift₂
    (fun r₁ r₂ => G.mul (G.comm r₁.u r₂.u) (G.comm r₁.u r₂.u))
    (fun _ _ _ _ h1 h2 => G.beta_well_defined _ _ _ _ h1 h2)

theorem beta_isCentral (x y : G.H0) : G.IsCentral (G.beta x y) := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      exact G.central_mul (G.comm_isCentral _ _) (G.comm_isCentral _ _)

theorem beta_self (x : G.H0) : G.beta x x = G.one := by
  induction x using Quotient.ind with
  | _ rx =>
    change G.mul (G.comm rx.u rx.u) (G.comm rx.u rx.u) = G.one
    rw [G.comm_self, G.mul_one]

theorem beta_inv_eq_swap (x y : G.H0) : G.inv (G.beta x y) = G.beta y x := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      change G.inv (G.mul (G.comm rx.u ry.u) (G.comm rx.u ry.u)) =
        G.mul (G.comm ry.u rx.u) (G.comm ry.u rx.u)
      rw [G.toGroupOps.inv_mul, G.comm_inv_eq_swap]

/-- Key relation `β(x, y)² = [x, y]` inside `H`. -/
theorem beta_sq_eq_comm (x y : G.H0) :
    G.mul (G.beta x y) (G.beta x y) = G.comm (G.eval x) (G.eval y) := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      change G.mul (G.mul (G.comm rx.u ry.u) (G.comm rx.u ry.u))
                   (G.mul (G.comm rx.u ry.u) (G.comm rx.u ry.u)) =
             G.comm (G.evalRep rx) (G.evalRep ry)
      rw [G.comm_sq_eq_comm_eval_left rx ry.u]
      change G.mul (G.comm (G.evalRep rx) ry.u) (G.comm (G.evalRep rx) ry.u) =
             G.comm (G.evalRep rx) (G.mul (G.mul ry.u ry.u) ry.z)
      rw [G.comm_mul_right, G.comm_central_right _ ry.hz, G.mul_one, G.comm_sq_right]

/-- Representative formula for the Baer abelian addition `a ⊕ b = a * b * β(a, b)⁻¹`. -/
def oplusRep (r₁ r₂ : H0Rep G) : H0Rep G :=
  ⟨G.mul r₁.u r₂.u,
   G.mul (G.mul r₁.z r₂.z) (G.comm r₂.u r₁.u),
   G.central_mul (G.central_mul r₁.hz r₂.hz) (G.comm_isCentral _ _)⟩

/-- Exact identity: `evalRep (oplusRep r₁ r₂) = evalRep r₁ * evalRep r₂ * ([u₁, u₂]²)⁻¹`. -/
theorem evalRep_oplusRep (r₁ r₂ : H0Rep G) :
    G.evalRep (G.oplusRep r₁ r₂) =
    G.mul (G.mul (G.evalRep r₁) (G.evalRep r₂))
          (G.inv (G.mul (G.comm r₁.u r₂.u) (G.comm r₁.u r₂.u))) := by
  simp only [evalRep, oplusRep]
  rw [G.toGroupOps.inv_mul, G.comm_inv_eq_swap]
  -- Expand LHS: (u1 u2)(u1 u2) * (z1 z2 [u2, u1])
  -- First note u2 * u1 = u1 * u2 * [u1, u2]⁻¹ = u1 * u2 * [u2, u1]
  have hswap : G.mul r₂.u r₁.u = G.mul (G.mul r₁.u r₂.u) (G.comm r₂.u r₁.u) :=
    G.swap_mul r₂.u r₁.u
  have hsq : G.mul (G.mul r₁.u r₂.u) (G.mul r₁.u r₂.u) =
      G.mul (G.mul (G.mul r₁.u r₁.u) (G.mul r₂.u r₂.u)) (G.comm r₂.u r₁.u) := by
    rw [G.mul_assoc r₁.u r₂.u (G.mul r₁.u r₂.u), ← G.mul_assoc r₂.u r₁.u r₂.u,
        hswap, G.mul_assoc (G.mul r₁.u r₂.u) (G.comm r₂.u r₁.u) r₂.u,
        G.comm_isCentral r₂.u r₁.u r₂.u,
        ← G.mul_assoc (G.mul r₁.u r₂.u) r₂.u (G.comm r₂.u r₁.u),
        ← G.mul_assoc r₁.u (G.mul (G.mul r₁.u r₂.u) r₂.u) (G.comm r₂.u r₁.u),
        ← G.mul_assoc r₁.u (G.mul r₁.u r₂.u) r₂.u,
        ← G.mul_assoc r₁.u r₁.u r₂.u,
        G.mul_assoc (G.mul r₁.u r₁.u) r₂.u r₂.u]
  rw [hsq]
  -- Now move central factors z1, z2, [u2, u1] on both sides
  have hc1 := r₁.hz
  have hc2 := r₂.hz
  have hcc := G.comm_isCentral r₂.u r₁.u
  -- Rewrite RHS to bring u1^2 u2^2 to the front
  have hRHS : G.mul (G.mul (G.mul (G.mul r₁.u r₁.u) r₁.z) (G.mul (G.mul r₂.u r₂.u) r₂.z))
                    (G.mul (G.comm r₂.u r₁.u) (G.comm r₂.u r₁.u)) =
              G.mul (G.mul (G.mul (G.mul r₁.u r₁.u) (G.mul r₂.u r₂.u)) (G.mul r₁.z r₂.z))
                    (G.mul (G.comm r₂.u r₁.u) (G.comm r₂.u r₁.u)) := by
    congr 1
    rw [G.mul_assoc (G.mul r₁.u r₁.u) r₁.z (G.mul (G.mul r₂.u r₂.u) r₂.z),
        ← G.mul_assoc r₁.z (G.mul r₂.u r₂.u) r₂.z,
        hc1 (G.mul r₂.u r₂.u),
        G.mul_assoc (G.mul r₂.u r₂.u) r₁.z r₂.z,
        ← G.mul_assoc (G.mul r₁.u r₁.u) (G.mul r₂.u r₂.u) (G.mul r₁.z r₂.z)]
  rw [hRHS]
  -- Now LHS is (U * C) * ((z1 z2) * C) and RHS is (U * (z1 z2)) * (C * C)
  rw [G.mul_assoc (G.mul (G.mul r₁.u r₁.u) (G.mul r₂.u r₂.u)) (G.comm r₂.u r₁.u),
      ← G.mul_assoc (G.comm r₂.u r₁.u) (G.mul r₁.z r₂.z) (G.comm r₂.u r₁.u),
      hcc (G.mul r₁.z r₂.z),
      G.mul_assoc (G.mul r₁.z r₂.z) (G.comm r₂.u r₁.u) (G.comm r₂.u r₁.u),
      ← G.mul_assoc (G.mul (G.mul r₁.u r₁.u) (G.mul r₂.u r₂.u))]

/-- The Baer abelian addition `x ⊕ y` on `H₀ = H² Z(H)`. -/
def oplus : G.H0 → G.H0 → G.H0 :=
  Quotient.lift₂
    (fun r₁ r₂ => Quotient.mk G.h0Setoid (G.oplusRep r₁ r₂))
    (fun r₁ r₂ r₁' r₂' h1 h2 => by
      apply Quotient.sound
      change G.evalRep (G.oplusRep r₁ r₂) = G.evalRep (G.oplusRep r₁' r₂')
      rw [G.evalRep_oplusRep, G.evalRep_oplusRep, h1, h2, G.beta_well_defined r₁ r₁' r₂ r₂' h1 h2])

/-- Evaluation identity: `eval (x ⊕ y) = eval x * eval y * β(x, y)⁻¹`. -/
theorem eval_oplus (x y : G.H0) :
    G.eval (G.oplus x y) = G.mul (G.mul (G.eval x) (G.eval y)) (G.inv (G.beta x y)) := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      exact G.evalRep_oplusRep rx ry

/-- Identity element `0_⊕ = 1 ∈ H₀`. -/
def zeroH0 : G.H0 := G.mkH0 G.one G.one G.central_one

theorem eval_zeroH0 : G.eval G.zeroH0 = G.one := by
  change G.mul (G.mul G.one G.one) G.one = G.one
  rw [G.one_mul, G.one_mul]

/-- Inverse `⊖ x` in `(H₀, ⊕)`, coinciding with `x⁻¹` in `H`. -/
def negH0 : G.H0 → G.H0 :=
  Quotient.lift
    (fun r => G.mkH0 (G.inv r.u) (G.inv r.z) (G.central_inv r.hz))
    (fun r₁ r₂ h => by
      apply Quotient.sound
      change G.mul (G.mul (G.inv r₁.u) (G.inv r₁.u)) (G.inv r₁.z) =
             G.mul (G.mul (G.inv r₂.u) (G.inv r₂.u)) (G.inv r₂.z)
      have hinv : ∀ r : H0Rep G,
          G.mul (G.mul (G.inv r.u) (G.inv r.u)) (G.inv r.z) = G.inv (G.evalRep r) := by
        intro r
        simp only [evalRep]
        rw [G.toGroupOps.inv_mul, G.toGroupOps.inv_mul,
            (G.central_inv r.hz) (G.mul (G.inv r.u) (G.inv r.u))]
      rw [hinv r₁, hinv r₂, h])

theorem eval_negH0 (x : G.H0) : G.eval (G.negH0 x) = G.inv (G.eval x) := by
  induction x using Quotient.ind with
  | _ r =>
    change G.mul (G.mul (G.inv r.u) (G.inv r.u)) (G.inv r.z) = G.inv (G.evalRep r)
    simp only [evalRep]
    rw [G.toGroupOps.inv_mul, G.toGroupOps.inv_mul,
        (G.central_inv r.hz) (G.mul (G.inv r.u) (G.inv r.u))]

/-- Central element injection `Z(H) ↪ H₀`. -/
def centralToH0 (c : H) (hc : G.IsCentral c) : G.H0 :=
  G.mkH0 G.one c hc

theorem eval_centralToH0 (c : H) (hc : G.IsCentral c) : G.eval (G.centralToH0 c hc) = c := by
  change G.mul (G.mul G.one G.one) c = c
  rw [G.one_mul, G.one_mul]

/-- `β(x, c) = 1` whenever `c ∈ Z(H)`. -/
theorem beta_central_right (x : G.H0) (c : H) (hc : G.IsCentral c) :
    G.beta x (G.centralToH0 c hc) = G.one := by
  induction x using Quotient.ind with
  | _ r =>
    change G.mul (G.comm r.u G.one) (G.comm r.u G.one) = G.one
    rw [G.comm_central_right r.u G.central_one, G.mul_one]

theorem beta_central_left (c : H) (hc : G.IsCentral c) (y : G.H0) :
    G.beta (G.centralToH0 c hc) y = G.one := by
  have h := G.beta_central_right y c hc
  rw [← G.beta_inv_eq_swap] at h
  have h2 := congrArg G.inv h
  rw [G.toGroupOps.inv_inv, G.toGroupOps.inv_one] at h2
  exact h2

/-- `β` is multiplicative in its left argument under `⊕`. -/
theorem beta_oplus_left (x y z : G.H0) :
    G.beta (G.oplus x y) z = G.mul (G.beta x z) (G.beta y z) := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      induction z using Quotient.ind with
      | _ rz =>
        change G.mul (G.comm (G.mul rx.u ry.u) rz.u) (G.comm (G.mul rx.u ry.u) rz.u) =
          G.mul (G.mul (G.comm rx.u rz.u) (G.comm rx.u rz.u))
                (G.mul (G.comm ry.u rz.u) (G.comm ry.u rz.u))
        rw [G.comm_mul_left]
        have hcc := G.comm_isCentral ry.u rz.u (G.comm rx.u rz.u)
        rw [G.mul_assoc (G.comm rx.u rz.u) (G.comm ry.u rz.u),
            ← G.mul_assoc (G.comm ry.u rz.u) (G.comm rx.u rz.u),
            hcc,
            G.mul_assoc (G.comm rx.u rz.u) (G.comm ry.u rz.u),
            ← G.mul_assoc (G.comm rx.u rz.u) (G.comm rx.u rz.u)]

/-- `β` is multiplicative in its right argument under `⊕`. -/
theorem beta_oplus_right (x y z : G.H0) :
    G.beta x (G.oplus y z) = G.mul (G.beta x y) (G.beta x z) := by
  have h := G.beta_oplus_left y z x
  have h2 := congrArg G.inv h
  rw [G.beta_inv_eq_swap, G.toGroupOps.inv_mul, G.beta_inv_eq_swap, G.beta_inv_eq_swap,
      (G.beta_isCentral x z) (G.beta x y)] at h2
  exact h2

/-- Commutativity of `(H₀, ⊕)` (Sabatini Lemma 3.2). -/
theorem oplus_comm (x y : G.H0) : G.oplus x y = G.oplus y x := by
  apply G.eval_inj
  rw [G.eval_oplus, G.eval_oplus]
  rw [G.swap_mul (G.eval y) (G.eval x), ← G.beta_sq_eq_comm y x,
      G.mul_assoc (G.mul (G.eval x) (G.eval y))]
  congr 1
  rw [← G.beta_inv_eq_swap x y, G.toGroupOps.inv_inv,
      G.mul_assoc, G.inv_mul_cancel, G.mul_one]

/-- Associativity of `(H₀, ⊕)` (Sabatini Lemma 3.2). -/
theorem oplus_assoc (x y z : G.H0) :
    G.oplus (G.oplus x y) z = G.oplus x (G.oplus y z) := by
  apply G.eval_inj
  rw [G.eval_oplus, G.eval_oplus, G.eval_oplus, G.eval_oplus,
      G.beta_oplus_left, G.beta_oplus_right]
  rw [G.toGroupOps.inv_mul, G.toGroupOps.inv_mul]
  have hxy := G.central_inv (G.beta_isCentral x y)
  have hxz := G.central_inv (G.beta_isCentral x z)
  have hyz := G.central_inv (G.beta_isCentral y z)
  -- Move central factors to the right on both sides: (ex * ey * ez) * (b_xy⁻¹ * b_xz⁻¹ * b_yz⁻¹)
  rw [G.mul_assoc (G.mul (G.eval x) (G.eval y)) (G.inv (G.beta x y)) (G.eval z),
      hxy (G.eval z),
      ← G.mul_assoc (G.mul (G.eval x) (G.eval y)) (G.eval z) (G.inv (G.beta x y)),
      G.mul_assoc (G.mul (G.mul (G.eval x) (G.eval y)) (G.eval z)) (G.inv (G.beta x y))]
  rw [← G.mul_assoc (G.eval x) (G.mul (G.eval y) (G.eval z)) (G.inv (G.beta y z)),
      ← G.mul_assoc (G.eval x) (G.eval y) (G.eval z),
      G.mul_assoc (G.mul (G.mul (G.eval x) (G.eval y)) (G.eval z)) (G.inv (G.beta y z))]
  congr 1
  -- Show b_xy⁻¹ * (b_yz⁻¹ * b_xz⁻¹) = b_yz⁻¹ * (b_xz⁻¹ * b_xy⁻¹)
  rw [hxz (G.inv (G.beta x y)), ← G.mul_assoc (G.inv (G.beta y z)) (G.inv (G.beta x y)),
      hyz (G.inv (G.beta x y)), G.mul_assoc, hyz (G.inv (G.beta x z))]

theorem zero_oplus (x : G.H0) : G.oplus G.zeroH0 x = x := by
  apply G.eval_inj
  rw [G.eval_oplus, G.eval_zeroH0, G.one_mul]
  have hb : G.beta G.zeroH0 x = G.one := G.beta_central_left G.one G.central_one x
  rw [hb, G.toGroupOps.inv_one, G.mul_one]

theorem oplus_zero (x : G.H0) : G.oplus x G.zeroH0 = x := by
  rw [G.oplus_comm, G.zero_oplus]

theorem neg_oplus (x : G.H0) : G.oplus (G.negH0 x) x = G.zeroH0 := by
  apply G.eval_inj
  rw [G.eval_oplus, G.eval_negH0, G.inv_mul_cancel, G.one_mul, G.eval_zeroH0]
  -- Show β(negH0 x, x) = 1
  have hb : G.beta (G.negH0 x) x = G.one := by
    induction x using Quotient.ind with
    | _ r =>
      change G.mul (G.comm (G.inv r.u) r.u) (G.comm (G.inv r.u) r.u) = G.one
      rw [G.comm_inv_left, G.comm_self, G.toGroupOps.inv_one, G.mul_one]
  rw [hb, G.toGroupOps.inv_one]

theorem oplus_neg (x : G.H0) : G.oplus x (G.negH0 x) = G.zeroH0 := by
  rw [G.oplus_comm, G.neg_oplus]

/-- The bundled abelian `GroupOps` structure on `(H₀, ⊕)` (Sabatini Lemma 3.2). -/
def baerAbelianGroup : GroupOps G.H0 where
  one := G.zeroH0
  mul := G.oplus
  inv := G.negH0
  mul_assoc := G.oplus_assoc
  one_mul := G.zero_oplus
  mul_one := G.oplus_zero
  inv_mul_cancel := G.neg_oplus
  mul_inv_cancel := G.oplus_neg

/-- **Sabatini Lemma 3.2 (Abelianity):** `(H₀, ⊕)` is an abelian group. -/
theorem sabatini_baer_abelian :
    ∀ x y : G.H0, G.baerAbelianGroup.mul x y = G.baerAbelianGroup.mul y x :=
  G.oplus_comm

/-- Scalar multiples `j •_⊕ y` in `(H₀, ⊕)` agree identically with powers `y^j` in `H`! -/
theorem eval_baer_pow (y : G.H0) (j : Nat) :
    G.eval (G.baerAbelianGroup.pow y j) = G.toGroupOps.pow (G.eval y) j := by
  induction j with
  | zero => exact G.eval_zeroH0
  | succ j ih =>
    change G.eval (G.oplus (G.baerAbelianGroup.pow y j) y) =
      G.mul (G.toGroupOps.pow (G.eval y) j) (G.eval y)
    rw [G.eval_oplus, ih]
    -- Show β(j •_⊕ y, y) = 1 by induction on j
    have hb : ∀ n : Nat, G.beta (G.baerAbelianGroup.pow y n) y = G.one := by
      intro n
      induction n with
      | zero => exact G.beta_central_left G.one G.central_one y
      | succ n ihn =>
        change G.beta (G.oplus (G.baerAbelianGroup.pow y n) y) y = G.one
        rw [G.beta_oplus_left, ihn, G.beta_self, G.mul_one]
    rw [hb j, G.toGroupOps.inv_one, G.mul_one]

/-- `β(x, j •_⊕ y) = β(x, y)^j`. -/
theorem beta_baer_pow_right (x y : G.H0) (j : Nat) :
    G.beta x (G.baerAbelianGroup.pow y j) = G.toGroupOps.pow (G.beta x y) j := by
  induction j with
  | zero => exact G.beta_central_right x G.one G.central_one
  | succ j ih =>
    change G.beta x (G.oplus (G.baerAbelianGroup.pow y j) y) =
      G.mul (G.toGroupOps.pow (G.beta x y) j) (G.beta x y)
    rw [G.beta_oplus_right, ih]

/-- **Sabatini Lemma 3.3 (Exact Progression Formula — Forward):**
For any `x, y ∈ H₀`, setting `z := y ⊕ β(x, y)⁻¹ ∈ H₀` gives
`eval (x ⊕ (j •_⊕ y)) = eval x * (eval z)^j` for EVERY `j : Nat`. -/
theorem sabatini_baer_prog_forward (x y : G.H0) :
    ∃ z : G.H0, ∀ j : Nat,
      G.eval (G.oplus x (G.baerAbelianGroup.pow y j)) =
      G.mul (G.eval x) (G.toGroupOps.pow (G.eval z) j) := by
  let c := G.inv (G.beta x y)
  have hc : G.IsCentral c := G.central_inv (G.beta_isCentral x y)
  let z := G.oplus y (G.centralToH0 c hc)
  have hz_eval : G.eval z = G.mul (G.eval y) c := by
    rw [G.eval_oplus, G.eval_centralToH0, G.beta_central_right, G.toGroupOps.inv_one, G.mul_one]
  refine ⟨z, fun j => ?_⟩
  rw [G.eval_oplus, G.eval_baer_pow, G.beta_baer_pow_right, hz_eval]
  have hcomm_yc : G.mul (G.eval y) c = G.mul c (G.eval y) := (hc (G.eval y)).symm
  rw [G.toGroupOps.pow_mul_of_comm (G.eval y) c hcomm_yc j, G.mul_assoc]
  -- Show (β(x, y)^j)⁻¹ = (β(x, y)⁻¹)^j
  have hpow_inv : ∀ n : Nat, G.inv (G.toGroupOps.pow (G.beta x y) n) = G.toGroupOps.pow c n := by
    intro n
    induction n with
    | zero => exact G.toGroupOps.inv_one
    | succ n ihn =>
      simp only [GroupOps.pow]
      rw [G.toGroupOps.inv_mul, ihn, (hc (G.toGroupOps.pow c n)).symm]
  rw [hpow_inv j]

/-- **Sabatini Lemma 3.3 (Exact Progression Formula — Reverse):**
For any `x, z ∈ H₀`, setting `y := z ⊕ β(x, z) ∈ H₀` gives
`eval (x ⊕ (j •_⊕ y)) = eval x * (eval z)^j` for EVERY `j : Nat`. -/
theorem sabatini_baer_prog_reverse (x z : G.H0) :
    ∃ y : G.H0, ∀ j : Nat,
      G.eval (G.oplus x (G.baerAbelianGroup.pow y j)) =
      G.mul (G.eval x) (G.toGroupOps.pow (G.eval z) j) := by
  let b := G.beta x z
  have hb : G.IsCentral b := G.beta_isCentral x z
  let y := G.oplus z (G.centralToH0 b hb)
  have hy_eval : G.eval y = G.mul (G.eval z) b := by
    rw [G.eval_oplus, G.eval_centralToH0, G.beta_central_right, G.toGroupOps.inv_one, G.mul_one]
  have hbeta_xy : G.beta x y = b := by
    rw [G.beta_oplus_right, G.beta_central_right, G.mul_one]
  refine ⟨y, fun j => ?_⟩
  rw [G.eval_oplus, G.eval_baer_pow, G.beta_baer_pow_right, hy_eval, hbeta_xy]
  have hcomm_zb : G.mul (G.eval z) b = G.mul b (G.eval z) := (hb (G.eval z)).symm
  rw [G.toGroupOps.pow_mul_of_comm (G.eval z) b hcomm_zb j]
  rw [G.mul_assoc (G.eval x), G.mul_assoc (G.toGroupOps.pow (G.eval z) j),
      G.mul_inv_cancel, G.mul_one]

/-- **Sabatini Lemma 3.3 (Exact Equivalence of `k`-AP-Free Subsets for ALL `k`):**
A subset `S ⊆ H₀` is `k`-AP-free in the non-abelian group `H` if and only if `S` is `k`-AP-free
in the abelian Baer group `(H₀, ⊕)`. -/
theorem sabatini_baer_k_ap_free_iff (k : Nat) (S : G.H0 → Prop) :
    G.toGroupOps.IsKAPFree k (fun h => ∃ x : G.H0, G.eval x = h ∧ S x) ↔
    G.baerAbelianGroup.IsKAPFree k S := by
  constructor
  · -- Non-abelian k-AP-free → Abelian k-AP-free
    intro hH ⟨x, y, hmem, hdist⟩
    obtain ⟨z, hz⟩ := G.sabatini_baer_prog_forward x y
    apply hH
    refine ⟨G.eval x, G.eval z, ?_, ?_⟩
    · intro i hi
      refine ⟨G.oplus x (G.baerAbelianGroup.pow y i), hz i, hmem i hi⟩
    · intro i j hi hj hij heq
      rw [← hz i, ← hz j] at heq
      exact hdist i j hi hj hij (G.eval_inj heq)
  · -- Abelian k-AP-free → Non-abelian k-AP-free
    intro hAb ⟨a, d, hmem, hdist⟩
    cases k with
    | zero =>
      exact hAb ⟨G.zeroH0, G.zeroH0, fun i hi => absurd hi (Nat.not_lt_zero i),
        fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k' =>
      cases k' with
      | zero =>
        obtain ⟨x, hx, hSx⟩ := hmem 0 (Nat.zero_lt_succ 0)
        apply hAb
        refine ⟨x, G.zeroH0, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := Nat.lt_one_iff.1 hi
          subst hi0
          change S (G.oplus x G.zeroH0)
          rw [G.oplus_zero]
          exact hSx
        · intro i j hi hj hij
          omega
      | succ k'' =>
        -- k ≥ 2: both a = a * d^0 and a * d = a * d^1 lie in H₀, so x ∈ H₀ and z = x⁻¹ (a d) ∈ H₀!
        obtain ⟨x, hx, _⟩ := hmem 0 (Nat.zero_lt_succ _)
        rw [GroupOps.pow, G.mul_one] at hx
        obtain ⟨x1, hx1, _⟩ := hmem 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
        rw [G.toGroupOps.pow_one] at hx1
        -- Construct z ∈ H₀ with eval z = d: since eval x = a and eval x1 = a * d,
        -- z := x⁻¹ * x1 ∈ H₀! Wait: H₀ is a subgroup of H too! Let's show eval (negH0 x ⊕ x1) * β(negH0 x, x1) = a⁻¹ * (a d) = d!
        let c := G.beta (G.negH0 x) x1
        have hc : G.IsCentral c := G.beta_isCentral _ _
        let z := G.oplus (G.oplus (G.negH0 x) x1) (G.centralToH0 c hc)
        have hz_eval : G.eval z = d := by
          rw [G.eval_oplus, G.eval_centralToH0, G.beta_central_right, G.toGroupOps.inv_one, G.mul_one,
              G.eval_oplus, G.eval_negH0, hx, hx1, G.mul_assoc, G.inv_mul_cancel, G.mul_one]
          rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
        obtain ⟨y, hy⟩ := G.sabatini_baer_prog_reverse x z
        apply hAb
        refine ⟨x, y, ?_, ?_⟩
        · intro i hi
          obtain ⟨xi, hxi, hSxi⟩ := hmem i hi
          have heq : G.eval (G.oplus x (G.baerAbelianGroup.pow y i)) = G.eval xi := by
            rw [hy i, hx, hz_eval, hxi]
          change S (G.oplus x (G.baerAbelianGroup.pow y i))
          rw [G.eval_inj heq]
          exact hSxi
        · intro i j hi hj hij heq
          apply hdist i j hi hj hij
          change G.oplus x (G.baerAbelianGroup.pow y i) = G.oplus x (G.baerAbelianGroup.pow y j) at heq
          rw [← hx, ← hz_eval, ← hy i, ← hy j, heq]

/-- **Sabatini Combined Transfer Theorem (Lemmas 2.1 + 3.2 + 3.3):**
For any finite class-2 nilpotent group `H` with explicit duplicate-free list `H0List` of elements
of `H₀ = H² Z(H)` whose images under `eval` are distinct: if every duplicate-free `k`-AP-free
subset of the **abelian** Baer group `(H₀, ⊕)` has size at most `rAb`, then every duplicate-free
`k`-AP-free subset `A ⊆ H` satisfies `|A| * |H₀| ≤ rAb * |H|`. -/
theorem sabatini_class2_density_transfer [DecidableEq H] [DecidableEq G.H0]
    (elems : List H) (hnd : elems.Nodup) (hcomp : ∀ x : H, x ∈ elems)
    (H0List : List G.H0) (hH0_nd : H0List.Nodup)
    (k rAb : Nat) (A : List H) (hA_nd : A.Nodup)
    (hA_free : G.toGroupOps.IsKAPFree k (fun x => x ∈ A))
    (hAb_bound : ∀ B : List G.H0, B.Nodup → (∀ x, x ∈ B → x ∈ H0List) →
      G.baerAbelianGroup.IsKAPFree k (fun x => x ∈ B) → B.length ≤ rAb) :
    A.length * H0List.length ≤ rAb * elems.length := by
  let fg : FinGroup H := { G.toGroupOps with elems := elems, nodup := hnd, complete := hcomp }
  let imgH0 : List H := H0List.map G.eval
  have himg_len : imgH0.length = H0List.length := List.length_map ..
  have himg_nd : imgH0.Nodup :=
    list_map_nodup_of_inj H0List G.eval hH0_nd (fun _ _ heq => G.eval_inj heq)
  rw [← himg_len]
  apply sabatini_lemma_2_1_subgroup_density fg k rAb imgH0 A himg_nd hA_nd hA_free
  intro B hB_nd hB_sub hB_free
  let B0 := H0List.filter (fun x => decide (G.eval x ∈ B))
  have hB0_nd : B0.Nodup := hH0_nd.filter _
  have hB0_sub : ∀ x, x ∈ B0 → x ∈ H0List := fun _ hx => (List.mem_filter.1 hx).1
  have hB0_map_nd : (B0.map G.eval).Nodup :=
    list_map_nodup_of_inj B0 G.eval hB0_nd (fun _ _ heq => G.eval_inj heq)
  have hB0_mem : ∀ h : H, h ∈ B0.map G.eval ↔ h ∈ B := by
    intro h
    constructor
    · intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩
      exact of_decide_eq_true (List.mem_filter.1 hx).2
    · intro hm
      have hmi := hB_sub h hm
      rw [List.mem_map] at hmi
      rcases hmi with ⟨x, hx, rfl⟩
      rw [List.mem_map]
      exact ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true hm⟩, rfl⟩
  have hlen : B.length = B0.length := by
    have hsum := listSum_bijection (B0.map G.eval) B hB0_map_nd hB_nd hB0_mem (fun _ => 1)
    rw [listSum_const, listSum_const, Nat.one_mul, Nat.one_mul, List.length_map] at hsum
    exact hsum.symm
  rw [hlen]
  apply hAb_bound B0 hB0_nd hB0_sub
  rw [← G.sabatini_baer_k_ap_free_iff k (fun x => x ∈ B0)]
  intro ⟨a, d, hmem, hdist⟩
  apply hB_free
  refine ⟨a, d, ?_, hdist⟩
  intro i hi
  obtain ⟨x, hx, hxB0⟩ := hmem i hi
  rw [← hx]
  exact of_decide_eq_true (List.mem_filter.1 hxB0).2

end Class2Group

end TenFrontiers.Sabatini
