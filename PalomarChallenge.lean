module

@[expose] public section

/-!
# Palomar Challenge Surface — Progression-Free Sets & Erdős #142 Frontiers (Zero-Import Lean 4.35.0)
10 self-contained theorems on progression-free sets across finite groups, cyclic groups,
higher-dimensional reducible blocks, 4-AP tensor slice rank, integer spheres, exact Roth
numbers, Varnavides 3-AP counting, and biased Maker–Breaker k-AP games.
-/

namespace TenFrontiers.Palomar

/-! ### 1. Varnavides 3-AP Counting on `{0, ..., N - 1}` -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with | 0 => 0 | k + 1 => sumNat k f + f k
def cardOn (N : Nat) (A : Nat → Bool) : Nat := sumNat N (fun x => if A x then 1 else 0)
def count3APs (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun d0 => let d := d0 + 1
    sumNat N (fun x => if x + 2 * d < N && A x && A (x + d) && A (x + 2 * d) then 1 else 0))

/-! ### 2. Elsholtz–Roth Discrete Block Induction & 3D Block `T₃(1/8, 2/5)` -/
def addMod (Q a b : Nat) : Nat := (a + b) % (4 * Q)
def prodAdd {α : Type} (Q : Nat) (add : α → α → α) : (α × Nat) → (α × Nat) → (α × Nat)
  | (a₁, t₁), (a₂, t₂) => (add a₁ a₂, addMod Q t₁ t₂)
def NonMidpointReducible {α : Type} (add : α → α → α) (S : α → Prop) : Prop :=
  ∀ T : List α, T ≠ [] → (∀ x, x ∈ T → S x) →
    ∃ y, y ∈ T ∧ ∀ x, x ∈ T → ∀ z, z ∈ T → x ≠ z → add x z ≠ add y y
structure IsBlock {α : Type} (Q : Nat) (add : α → α → α) (B : α → Nat → Prop) : Prop where
  level_lt : ∀ x t, B x t → t < 3 * Q
  no_wrap : ∀ x tx y ty z tz, B x tx → B y ty → B z tz → tx + tz = 2 * ty + 4 * Q → add x z ≠ add y y
  slices_red : ∀ t, t < 3 * Q → NonMidpointReducible add (fun x => B x t)
def BPlus {α : Type} (Q : Nat) (B : α → Nat → Prop) (F : α → Prop) (β : Nat) : (α × Nat) → Nat → Prop
  | (x', t), w =>
    (Q ≤ w ∧ w < 3 * Q ∧ B x' t ∧ w + β ≤ t + 2 * Q) ∨
    (w < Q ∧ t < 4 * Q ∧ let τ := t % (2 * Q)
      w + β ≤ τ + Q ∧ τ < w + β ∧ (if τ < Q then B x' τ else F x'))
def F1 (Q u : Nat) : Prop := u < 4 * Q ∧ u % (2 * Q) < Q
def EBlock (Q γ u s : Nat) : Prop :=
  (s < Q ∧ u < 4 * Q ∧ u % (2 * Q) < Q ∧ u % (2 * Q) + γ < s + 2 * Q) ∨
  (Q ≤ s ∧ s < 3 * Q ∧ s ≤ u + γ ∧ u < 2 * Q)
def T3Block (Q β γ : Nat) : (Nat × Nat) → Nat → Prop := BPlus Q (EBlock Q γ) (F1 Q) β
def inEBool (Q γ u s : Nat) : Bool :=
  (s < Q && u < 4 * Q && u % (2 * Q) < Q && u % (2 * Q) + γ < s + 2 * Q) ||
  (Q ≤ s && s < 3 * Q && s ≤ u + γ && u < 2 * Q)
def inT3Bool (Q β γ u s w : Nat) : Bool :=
  (Q ≤ w && w < 3 * Q && inEBool Q γ u s && w + β ≤ s + 2 * Q) ||
  (w < Q && s < 4 * Q && let τ := s % (2 * Q)
    w + β ≤ τ + Q && τ < w + β && (if τ < Q then inEBool Q γ u τ else u < 4 * Q && u % (2 * Q) < Q))
def countRangeBool (n : Nat) (p : Nat → Bool) : Nat :=
  match n with | 0 => 0 | k + 1 => countRangeBool k p + if p k then 1 else 0

/-! ### 3. Karingula–Lovett 4-AP Tensor Slice Rank & Behrend–Rankin `ℓ_{2m}`-Spheres -/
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
def fsum {F α : Type} [DecidableEq F] (K : FieldOps F) (l : List α) (f : α → F) : F :=
  match l with | [] => K.zero | x :: xs => K.add (f x) (fsum K xs f)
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
def phi4AP {G : Type} [DecidableEq G] (A : FinAbGroup G) (p : G × G) : G × G :=
  (A.add (A.add p.2 p.2) (A.neg p.1), A.add (A.add (A.add p.2 p.2) p.2) (A.neg (A.add p.1 p.1)))
inductive FourSlice (G F : Type) where
  | dir0 (f : G → F) (H : G → G → G → F)
  | dir1 (f : G → F) (H : G → G → G → F)
  | dir2 (f : G → F) (H : G → G → G → F)
  | dir3 (f : G → F) (H : G → G → G → F)
def evalSlice {G F : Type} [DecidableEq F] (K : FieldOps F) : FourSlice G F → G → G → G → G → F
  | .dir0 f H, x₁, x₂, x₃, x₄ => K.mul (f x₁) (H x₂ x₃ x₄)
  | .dir1 f H, x₁, x₂, x₃, x₄ => K.mul (f x₂) (H x₁ x₃ x₄)
  | .dir2 f H, x₁, x₂, x₃, x₄ => K.mul (f x₃) (H x₁ x₂ x₄)
  | .dir3 f H, x₁, x₂, x₃, x₄ => K.mul (f x₄) (H x₁ x₂ x₃)
def IsFaithful4APTensor {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (S : G → G → G → G → F) : Prop :=
  ∀ x₁ x₂ x₃ x₄ : G, S x₁ x₂ x₃ x₄ ≠ K.zero ↔ (x₃, x₄) = phi4AP A (x₁, x₂)
def HasSliceRankAtMost {G F : Type} [DecidableEq F] (K : FieldOps F)
    (S : G → G → G → G → F) (R : Nat) : Prop :=
  ∃ slices : List (FourSlice G F), slices.length ≤ R ∧
    ∀ x₁ x₂ x₃ x₄ : G, S x₁ x₂ x₃ x₄ = fsum K slices (fun s => evalSlice K s x₁ x₂ x₃ x₄)
def intSum (d : Nat) (f : Nat → Int) : Int :=
  match d with | 0 => 0 | k + 1 => intSum k f + f k

/-! ### 4. Sabatini Non-Abelian `k`-AP Density & Class-2 Nilpotent Baer Trick -/
structure GroupOps (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one
def gPow {G : Type} (gr : GroupOps G) (x : G) : Nat → G
  | 0 => gr.one | n + 1 => gr.mul (gPow gr x n) x
def IsKAPFreeGrp {G : Type} (gr : GroupOps G) (k : Nat) (A : G → Prop) : Prop :=
  ¬ ∃ a d : G, (∀ i, i < k → A (gr.mul a (gPow gr d i))) ∧
    (∀ i j, i < k → j < k → i ≠ j → gr.mul a (gPow gr d i) ≠ gr.mul a (gPow gr d j))
structure FinGroup (G : Type) [DecidableEq G] extends GroupOps G where
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems
structure Class2Group (H : Type) extends GroupOps H where
  comm_central : ∀ a b x : H,
    mul (mul (mul (inv a) (inv b)) (mul a b)) x = mul x (mul (mul (inv a) (inv b)) (mul a b))

/-! ### 5. Exact Roth Numbers `r_3(N)`, Modular 3-AP Saturation (`ℤ_m`), & Biased `(1:q)` Games -/
def Is3APFree (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < N) ∧ ∀ a d : Nat, 0 < d → a ∈ A → a + d ∈ A → a + 2 * d ∉ A
def IsExactR3 (N B : Nat) : Prop :=
  (∀ A : List Nat, Is3APFree N A → A.length ≤ B) ∧ ∃ W : List Nat, Is3APFree N W ∧ W.length = B
def Complete3APFreeZm (m : Nat) (A : List Nat) : Prop :=
  (A.Nodup ∧ (∀ x, x ∈ A → x < m) ∧
    ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A → x ≠ y → y ≠ z → x ≠ z → (x + z) % m ≠ (2 * y) % m) ∧
  ∀ w, w < m → w ∉ A →
    ∃ a, a ∈ A ∧ ∃ b, b ∈ A ∧ a ≠ b ∧ ((a + w) % m = (2 * b) % m ∨ (a + b) % m = (2 * w) % m)
def breakerSteps (H : List (List Nat)) : List Nat → List (List Nat)
  | [] => H | v :: vs => breakerSteps (H.filter (fun e => !(e.elem v))) vs
def makerStep (H : List (List Nat)) (x : Nat) : List (List Nat) := H.map (fun e => e.filter (· != x))
inductive BreakerWinsBiased (q : Nat) : List Nat → List (List Nat) → Bool → Prop where
  | empty_board (H : List (List Nat)) (turn : Bool) (hwin : ∀ e, e ∈ H → e ≠ []) :
      BreakerWinsBiased q [] H turn
  | breaker_move (board : List Nat) (H : List (List Nat)) (ys rem : List Nat)
      (hwin : ∀ e, e ∈ H → e ≠ []) (hys_nd : ys.Nodup)
      (hys_sub : ∀ y, y ∈ ys → y ∈ board) (hrem_sub : ∀ x, x ∈ rem → x ∈ board)
      (hdisj : ∀ y, y ∈ ys → y ∉ rem) (hcover : ∀ x, x ∈ board → x ∈ ys ∨ x ∈ rem)
      (hys_len : ys.length = min q board.length) (hrem_len : rem.length + ys.length = board.length)
      (hnext : BreakerWinsBiased q rem (breakerSteps H ys) false) :
      BreakerWinsBiased q board H true
  | maker_move (board : List Nat) (H : List (List Nat)) (hwin : ∀ e, e ∈ H → e ≠ [])
      (hnext : ∀ x, x ∈ board → BreakerWinsBiased q (board.filter (· != x)) (makerStep H x) true) :
      BreakerWinsBiased q board H false
def allKAPs (N k : Nat) : List (List Nat) :=
  (List.range N).flatMap (fun d0 => let d := d0 + 1
    let cnt := if (k - 1) * d < N then N - (k - 1) * d else 0
    (List.range cnt).map (fun a => (List.range k).map (fun i => a + i * d)))

/-! ## The 10 Palomar Challenge Theorems -/
theorem sabatini_lemma_2_1_subgroup_density {G : Type} [DecidableEq G] (gr : FinGroup G) (k rH : Nat)
    (H A : List G) (hH_nd : H.Nodup) (hA_nd : A.Nodup) (hA_free : IsKAPFreeGrp gr.toGroupOps k (fun x => x ∈ A))
    (hH_bound : ∀ B : List G, B.Nodup → (∀ x, x ∈ B → x ∈ H) → IsKAPFreeGrp gr.toGroupOps k (fun x => x ∈ B) → B.length ≤ rH) :
    A.length * H.length ≤ rH * gr.elems.length := by sorry

theorem sabatini_class2_baer_abelian_transfer {H : Type} (G : Class2Group H) :
    ∃ (Ab : Type) (grp : GroupOps Ab) (φ : Ab → H),
      (∀ x y, grp.mul x y = grp.mul y x) ∧ (∀ a b, φ a = φ b → a = b) ∧
      (∀ x : H, (∃ u z : H, (∀ y : H, G.mul z y = G.mul y z) ∧ G.mul (G.mul u u) z = x) ↔ ∃ a : Ab, φ a = x) ∧
      (∀ k : Nat, ∀ S : Ab → Prop, IsKAPFreeGrp grp k S ↔ IsKAPFreeGrp G.toGroupOps k (fun y => ∃ a : Ab, φ a = y ∧ S a)) := by sorry

theorem csajbok_nagy_thm_1_2_all_m (m : Nat) (hm : 1 ≤ m) :
    ∃ A : List Nat, Complete3APFreeZm m A ∧ A.length ^ 2 < 4 * m := by sorry

theorem karingula_lovett_thm_3_k4_maximal_slice_rank {G F : Type} [DecidableEq G] [DecidableEq F]
    (A : FinAbGroup G) (K : FieldOps F) (S : G → G → G → G → F)
    (hFaithful : IsFaithful4APTensor A K S) {R : Nat} (hSR : HasSliceRankAtMost K S R) :
    A.elems.length ≤ R := by sorry

theorem elsholtz_roth_thm_3_5_block_induction {α : Type} {Q β : Nat} (hQ : 1 ≤ Q) (hβ : β ≤ Q)
    {add : α → α → α} {B : α → Nat → Prop} {F : α → Prop}
    (hB : IsBlock Q add B) (hF : NonMidpointReducible add F) :
    IsBlock Q (prodAdd Q add) (BPlus Q B F β) := by sorry

theorem elsholtz_roth_T3_beats_EHPS_and_555tery :
    NonMidpointReducible (prodAdd 10 (prodAdd 10 (addMod 10))) (fun p => T3Block 10 5 16 p.1 p.2) ∧
    (∀ u s w : Nat, inT3Bool 10 5 16 u s w = true ↔ T3Block 10 5 16 (u, s) w) ∧
    sumNat 40 (fun w => sumNat 40 (fun s => countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w))) = 10522 ∧
    10522 ^ 2 * 24 ^ 3 > 7 ^ 3 * 64000 ^ 2 ∧ 10522 ^ 2 * 250 ^ 3 > 73 ^ 3 * 64000 ^ 2 := by sorry

theorem exact_r3_50_51_and_plateau :
    IsExactR3 50 16 ∧ IsExactR3 51 17 ∧ ∀ N : Nat, 41 ≤ N → N ≤ 50 → IsExactR3 N 16 := by sorry

theorem l2m_sphere_avoid_2m1_ap (d m : Nat) (hm : 1 ≤ m) (R : Int) (a v : Nat → Int)
    (hon : ∀ t : Nat, t ≤ 2 * m → intSum d (fun i => (a i + v i * (t : Int)) ^ (2 * m)) = R) :
    ∀ i, i < d → v i = 0 := by sorry

theorem varnavides_density_3_5_quadratic (N : Nat) (A : Nat → Bool)
    (hdense : 3 * N ≤ 5 * cardOn N A) :
    let Q := N / 300; 4 * (Q * N) ≤ 2560 * count3APs N A + 560 * (Q * Q) := by sorry

theorem biased_kap_maker_first_breaker_wins (N k q : Nat) (hk : 3 ≤ k) (hq : 1 ≤ q)
    (hcond : N * (N - 1) < 2 * (k - 1) * (q + 1) ^ (k - 1)) :
    BreakerWinsBiased q (List.range N) (allKAPs N k) false := by sorry

end TenFrontiers.Palomar
