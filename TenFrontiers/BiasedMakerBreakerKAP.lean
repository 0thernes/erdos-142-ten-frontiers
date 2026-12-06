module

@[expose] public section
/-!
# Area 9: General Biased `(1 : q)` Beck / Erdős–Selfridge Potential Theorem & `k`-AP Games

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`) Lean 4.35.0
formalization of the biased `(1 : q)` Maker–Breaker Potential Theorem (Beck 1982, generalizing
Erdős–Selfridge 1973 `q = 1`) and its exact specialization to `k`-term arithmetic progressions
on `[0, N)` for ALL `N`, `k ≥ 3`, and bias `q ≥ 1`.

Main theorems:
1. `biased_erdos_selfridge_breaker_first`: For ANY hypergraph `H` (edges `Nodup`, `|e| ≤ k`) and
   ANY integer bias `q ≥ 1`, if `potential (q + 1) k H < (q + 1) ^ k`, then Breaker has an explicit
   winning strategy in the Breaker-first `(1 : q)` Maker–Breaker game.
2. `biased_erdos_selfridge_maker_first`: If `potential (q + 1) k H < (q + 1) ^ (k - 1)` (`k ≥ 1`),
   then Breaker has an explicit winning strategy even when Maker moves first!
3. `kap_count_upper`: Exact integer bound `2 * (k - 1) * (allKAPs N k).length ≤ N * (N - 1)` for
   all `N : Nat`, `k ≥ 2`.
4. `biased_kap_maker_first_breaker_wins`: For EVERY `N : Nat`, `k ≥ 3`, `q ≥ 1`, whenever
   `N * (N - 1) < 2 * (k - 1) * (q + 1) ^ (k - 1)`, Breaker wins the Maker-first `(1 : q)` biased
   `k`-AP game on `[0, N)`!
-/

namespace TenFrontiers.BiasedMakerBreaker

/-! ## Part I: Hypergraph Potential & Exact Step Identities -/

/-- Exact integer edge weight `(q + 1)^(k - |e|)` (scales `(q + 1)^(-|e|)` by `(q + 1)^k`). -/
def edgeWeight (b k : Nat) (e : List Nat) : Nat :=
  b ^ (k - e.length)

def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

/-- Total integer potential `∑_{e ∈ H} b^(k - |e|)`. -/
def potential (b k : Nat) (H : List (List Nat)) : Nat :=
  listSum H (edgeWeight b k)

/-- Weighted degree of vertex `v` in `H`: sum of weights of live hyperedges containing `v`. -/
def vdeg (b k : Nat) (H : List (List Nat)) (v : Nat) : Nat :=
  listSum (H.filter (fun e => e.elem v)) (edgeWeight b k)

/-- Breaker claims `v`: delete every hyperedge containing `v`. -/
def breakerStep (H : List (List Nat)) (v : Nat) : List (List Nat) :=
  H.filter (fun e => !(e.elem v))

/-- Breaker claims a list of vertices sequentially. -/
def breakerSteps (H : List (List Nat)) : List Nat → List (List Nat)
  | [] => H
  | v :: vs => breakerSteps (breakerStep H v) vs

/-- Maker claims `x`: remove `x` from every surviving hyperedge. -/
def makerStep (H : List (List Nat)) (x : Nat) : List (List Nat) :=
  H.map (fun e => e.filter (· != x))

/-- Validity invariant: every edge in `H` is duplicate-free and has length at most `k`. -/
def ValidHypergraph (k : Nat) (H : List (List Nat)) : Prop :=
  ∀ e, e ∈ H → e.Nodup ∧ e.length ≤ k

/-- Exact conservation under `breakerStep`: `potential (breakerStep H v) + vdeg H v = potential H`. -/
theorem potential_breakerStep_add_vdeg (b k : Nat) (H : List (List Nat)) (v : Nat) :
    potential b k (breakerStep H v) + vdeg b k H v = potential b k H := by
  induction H with
  | nil => rfl
  | cons e es ih =>
    simp only [potential, breakerStep, vdeg, listSum, List.filter_cons] at ih ⊢
    cases he : e.elem v
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, listSum]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, listSum]
      omega

/-- Breaker's move never increases any vertex's weighted degree. -/
theorem vdeg_breakerStep_le (b k : Nat) (H : List (List Nat)) (y x : Nat) :
    vdeg b k (breakerStep H y) x ≤ vdeg b k H x := by
  induction H with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    simp only [vdeg, breakerStep, List.filter_cons] at ih ⊢
    cases hy : e.elem y <;> cases hx : e.elem x
    · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, List.filter_cons, hx]
      exact ih
    · simp only [Bool.not_false, ite_true, List.filter_cons, hx, listSum]
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact ih
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, listSum]
      omega

private theorem filter_ne_of_not_mem {x : Nat} {e : List Nat} (hx : x ∉ e) :
    e.filter (· != x) = e := by
  induction e with
  | nil => rfl
  | cons a as ih =>
    have hax : a ≠ x := fun heq => hx (heq ▸ List.mem_cons_self ..)
    have hxs : x ∉ as := fun hm => hx (List.mem_cons_of_mem a hm)
    simp only [List.filter_cons, bne_iff_ne]
    split
    · rw [ih hxs]
    · contradiction

/-- If `e` is `Nodup` and `x ∈ e`, filtering `· != x` decreases length by exactly `1`. -/
private theorem length_filter_ne_of_mem {x : Nat} {e : List Nat} (hnd : e.Nodup) (hx : x ∈ e) :
    (e.filter (· != x)).length + 1 = e.length := by
  induction e with
  | nil => cases hx
  | cons a as ih =>
    have h := List.nodup_cons.1 hnd
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.1 hx with rfl | hmem
    · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, filter_ne_of_not_mem h.1]
    · have hax : a ≠ x := fun heq => h.1 (heq ▸ hmem)
      have hsub := ih h.2 hmem
      simp only [bne_iff_ne]
      split
      · simp only [List.length_cons]; omega
      · contradiction

/-- Exact potential change under `makerStep`: when `b = q + 1`,
`potential (q + 1) k (makerStep H x) = potential (q + 1) k H + q * vdeg (q + 1) k H x`! -/
theorem potential_makerStep_eq (q k : Nat) (H : List (List Nat)) (x : Nat)
    (hvalid : ValidHypergraph k H) (hnoEmpty : ∀ e, e ∈ H → e ≠ []) :
    potential (q + 1) k (makerStep H x) =
    potential (q + 1) k H + q * vdeg (q + 1) k H x := by
  induction H with
  | nil => simp [potential, makerStep, vdeg, listSum]
  | cons e es ih =>
    have he_val := hvalid e (List.mem_cons_self ..)
    have he_ne := hnoEmpty e (List.mem_cons_self ..)
    have ih_eq := ih (fun e' h' => hvalid e' (List.mem_cons_of_mem e h'))
                     (fun e' h' => hnoEmpty e' (List.mem_cons_of_mem e h'))
    simp only [potential, makerStep, vdeg, List.map_cons, List.filter_cons, listSum] at ih_eq ⊢
    by_cases hx : x ∈ e
    · have helem : e.elem x = true := by rw [List.elem_eq_mem]; exact decide_eq_true hx
      rw [helem]
      simp only [ite_true, listSum]
      have hlen := length_filter_ne_of_mem he_val.1 hx
      have hpos : 1 ≤ e.length := by
        cases e with
        | nil => exact absurd rfl he_ne
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hsub : k - (e.filter (· != x)).length = (k - e.length) + 1 := by omega
      have hw : edgeWeight (q + 1) k (e.filter (· != x)) =
          edgeWeight (q + 1) k e + q * edgeWeight (q + 1) k e := by
        simp only [edgeWeight, hsub, Nat.pow_succ]
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ((q + 1) ^ (k - e.length)) q]
        omega
      rw [hw, Nat.mul_add]
      omega
    · have helem : e.elem x = false := by
        rw [List.elem_eq_mem]; exact decide_eq_false hx
      rw [helem, filter_ne_of_not_mem hx]
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- If `potential b k H < b ^ k`, then `H` contains no empty hyperedge (`[] ∉ H`). -/
theorem no_empty_of_potential_lt (b k : Nat) (H : List (List Nat))
    (hlt : potential b k H < b ^ k) : ∀ e, e ∈ H → e ≠ [] := by
  induction H with
  | nil => intro e he; cases he
  | cons a as ih =>
    intro e he hemp
    subst hemp
    simp only [potential, listSum] at hlt
    rcases List.mem_cons.1 he with h1 | h2
    · rw [← h1] at hlt
      simp only [edgeWeight, List.length_nil, Nat.sub_zero] at hlt
      omega
    · exact ih (by unfold potential; omega) [] h2 rfl

/-- `ValidHypergraph` is preserved by `breakerStep` and `makerStep`. -/
theorem valid_breakerStep {k : Nat} {H : List (List Nat)} (hv : ValidHypergraph k H) (v : Nat) :
    ValidHypergraph k (breakerStep H v) := by
  intro e he
  exact hv e (List.mem_filter.1 he).1

theorem valid_breakerSteps {k : Nat} {H : List (List Nat)} (hv : ValidHypergraph k H) (vs : List Nat) :
    ValidHypergraph k (breakerSteps H vs) := by
  induction vs generalizing H with
  | nil => exact hv
  | cons v vs ih => exact ih (valid_breakerStep hv v)

theorem valid_makerStep {k : Nat} {H : List (List Nat)} (hv : ValidHypergraph k H) (x : Nat) :
    ValidHypergraph k (makerStep H x) := by
  intro e he
  rw [makerStep, List.mem_map] at he
  rcases he with ⟨e0, he0, rfl⟩
  have h0 := hv e0 he0
  exact ⟨h0.1.filter _, Nat.le_trans (List.length_filter_le _ _) h0.2⟩

/-! ## Part II: Greedy `q`-Move Breaker Selection & Biased `(1 : q)` Game Semantics -/

/-- Pick the vertex in nonempty `board` maximizing `vdeg b k H`. -/
def pickBest (b k : Nat) (H : List (List Nat)) : List Nat → Nat
  | [] => 0
  | [v] => v
  | v :: vs =>
    let best := pickBest b k H vs
    if vdeg b k H best ≤ vdeg b k H v then v else best

theorem pickBest_mem (b k : Nat) (H : List (List Nat)) (board : List Nat) (hne : board ≠ []) :
    pickBest b k H board ∈ board := by
  induction board with
  | nil => exact absurd rfl hne
  | cons v vs ih =>
    cases vs with
    | nil => exact List.mem_cons_self ..
    | cons u us =>
      simp only [pickBest]
      split
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem v (ih (List.cons_ne_nil u us))

theorem pickBest_max (b k : Nat) (H : List (List Nat)) (board : List Nat) :
    ∀ x, x ∈ board → vdeg b k H x ≤ vdeg b k H (pickBest b k H board) := by
  induction board with
  | nil => intro x hx; cases hx
  | cons v vs ih =>
    cases vs with
    | nil =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hnil
      · exact Nat.le_refl _
      · cases hnil
    | cons u us =>
      intro x hx
      simp only [pickBest]
      have ih' := ih
      split
      · rename_i hge
        rcases List.mem_cons.1 hx with rfl | hxs
        · exact Nat.le_refl _
        · exact Nat.le_trans (ih' x hxs) hge
      · rename_i hlt
        rcases List.mem_cons.1 hx with rfl | hxs
        · omega
        · exact ih' x hxs

/-- Greedily pick up to `r` moves for Breaker from `board`, returning `(chosen, remBoard)`. -/
def greedyMoves (b k : Nat) : Nat → List Nat → List (List Nat) → List Nat × List Nat
  | 0, board, _ => ([], board)
  | _ + 1, [], _ => ([], [])
  | r + 1, v :: vs, H =>
    let y := pickBest b k H (v :: vs)
    let board' := (v :: vs).filter (· != y)
    let H' := breakerStep H y
    let (ys, rem) := greedyMoves b k r board' H'
    (y :: ys, rem)

private theorem length_filter_ne_lt {board : List Nat} {y : Nat} (hy : y ∈ board) :
    (board.filter (· != y)).length < board.length := by
  induction board with
  | nil => cases hy
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.1 hy with rfl | hmem
    · simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      have := List.length_filter_le (· != y) as
      omega
    · have hsub := ih hmem
      cases a != y <;> simp <;> omega

/-- Core biased Beck lemma: `r` greedy Breaker moves partition `board` into `ys ⊔ rem` (`ys.Nodup`)
and remove at least `r * vdeg H_after x` for every surviving vertex `x ∈ rem`! -/
theorem greedyMoves_properties (b k : Nat) :
    ∀ (r : Nat) (board : List Nat) (H : List (List Nat)),
      board.Nodup →
      let (ys, rem) := greedyMoves b k r board H
      rem.Nodup ∧
      ys.Nodup ∧
      (∀ y, y ∈ ys → y ∈ board) ∧
      (∀ x, x ∈ rem → x ∈ board) ∧
      (∀ y, y ∈ ys → y ∉ rem) ∧
      (∀ x, x ∈ board → x ∈ ys ∨ x ∈ rem) ∧
      (ys.length = min r board.length) ∧
      (rem.length + ys.length = board.length) ∧
      (∀ x, x ∈ rem →
        potential b k (breakerSteps H ys) + r * vdeg b k (breakerSteps H ys) x ≤ potential b k H) := by
  intro r
  induction r with
  | zero =>
    intro board H hnd
    simp only [greedyMoves, breakerSteps, List.length_nil, Nat.zero_min, Nat.add_zero, Nat.zero_mul]
    exact ⟨hnd, List.nodup_nil, (fun _ hy => by cases hy), (fun _ h => h), (fun _ hy => by cases hy),
      (fun _ h => Or.inr h), trivial, trivial, (fun _ _ => Nat.le_refl _)⟩
  | succ r ih =>
    intro board H hnd
    cases board with
    | nil =>
      simp only [greedyMoves, breakerSteps, List.length_nil, Nat.min_zero, Nat.add_zero]
      exact ⟨List.nodup_nil, List.nodup_nil, (fun _ hy => by cases hy), (fun _ h => h),
        (fun _ hy => by cases hy), (fun _ h => Or.inr h), trivial, trivial, (fun _ hx => by cases hx)⟩
    | cons v vs =>
      simp only [greedyMoves]
      let y := pickBest b k H (v :: vs)
      have hy_mem : y ∈ v :: vs := pickBest_mem b k H (v :: vs) (List.cons_ne_nil v vs)
      let board' := (v :: vs).filter (· != y)
      let H' := breakerStep H y
      have hnd' : board'.Nodup := hnd.filter _
      have hlen' : board'.length + 1 = (v :: vs).length := length_filter_ne_of_mem hnd hy_mem
      have ih_res := ih board' H' hnd'
      rcases hgm : greedyMoves b k r board' H' with ⟨ys, rem⟩
      rw [hgm] at ih_res
      rcases ih_res with ⟨hrem_nd, hys_nd, hys_sub, hrem_sub, hdisj, hcov, hys_len, hrem_len, hpot⟩
      have hy_not_b' : y ∉ board' := fun hm => by
        have hb := (List.mem_filter.1 hm).2
        simp at hb
      refine ⟨hrem_nd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.nodup_cons.2 ⟨fun hy_ys => hy_not_b' (hys_sub y hy_ys), hys_nd⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | htl
        · exact hy_mem
        · exact (List.mem_filter.1 (hys_sub z htl)).1
      · intro x hx
        exact (List.mem_filter.1 (hrem_sub x hx)).1
      · intro z hz hzr
        rcases List.mem_cons.1 hz with rfl | htl
        · exact hy_not_b' (hrem_sub y hzr)
        · exact hdisj z htl hzr
      · intro x hx
        by_cases hxy : x = y
        · exact Or.inl (hxy ▸ List.mem_cons_self ..)
        · have hxb' : x ∈ board' := List.mem_filter.2 ⟨hx, by simp [hxy]⟩
          rcases hcov x hxb' with hin | hrem_in
          · exact Or.inl (List.mem_cons_of_mem y hin)
          · exact Or.inr hrem_in
      · simp only [List.length_cons] at hlen' ⊢
        rw [hys_len]
        have hb' : board'.length = vs.length := by omega
        rw [hb']
        omega
      · simp only [List.length_cons] at hlen' ⊢
        omega
      · intro x hx
        have hx_b' : x ∈ board' := hrem_sub x hx
        have hx_b : x ∈ v :: vs := (List.mem_filter.1 hx_b').1
        have hstep1 : potential b k H' + vdeg b k H y = potential b k H :=
          potential_breakerStep_add_vdeg b k H y
        have hstep_ih := hpot x hx
        have hmono_steps : ∀ (L : List Nat) (G : List (List Nat)),
            vdeg b k (breakerSteps G L) x ≤ vdeg b k G x := by
          intro L
          induction L with
          | nil => intro G; exact Nat.le_refl _
          | cons u us ihu =>
            intro G
            exact Nat.le_trans (ihu (breakerStep G u)) (vdeg_breakerStep_le b k G u x)
        have hdeg_le_y : vdeg b k (breakerSteps H' ys) x ≤ vdeg b k H y :=
          Nat.le_trans (hmono_steps ys H')
            (Nat.le_trans (vdeg_breakerStep_le b k H y x) (pickBest_max b k H (v :: vs) x hx_b))
        change potential b k (breakerSteps H' ys) + (r + 1) * vdeg b k (breakerSteps H' ys) x ≤ potential b k H
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Inductive winning semantics for Breaker in the biased `(1 : q)` Maker–Breaker game:
- `breakerTurn = true`: Breaker chooses a duplicate-free subset `ys ⊆ board` of size `min q board.length`
  disjointly partitioning `board` into `ys ⊔ rem`, transitioning to `(rem, breakerSteps H ys, false)`.
- `breakerTurn = false`: For EVERY Maker move `x ∈ board`, Breaker wins from `(board \ {x}, makerStep H x, true)`.
- At every state, `[] ∉ H` (Maker has not completed a winning set). -/
inductive BreakerWinsBiased (q : Nat) : List Nat → List (List Nat) → Bool → Prop where
  | empty_board (H : List (List Nat)) (turn : Bool)
      (hwin : ∀ e, e ∈ H → e ≠ []) :
      BreakerWinsBiased q [] H turn
  | breaker_move (board : List Nat) (H : List (List Nat))
      (ys rem : List Nat)
      (hwin : ∀ e, e ∈ H → e ≠ [])
      (hys_nd : ys.Nodup)
      (hys_sub : ∀ y, y ∈ ys → y ∈ board)
      (hrem_sub : ∀ x, x ∈ rem → x ∈ board)
      (hdisj : ∀ y, y ∈ ys → y ∉ rem)
      (hcover : ∀ x, x ∈ board → x ∈ ys ∨ x ∈ rem)
      (hys_len : ys.length = min q board.length)
      (hrem_len : rem.length + ys.length = board.length)
      (hnext : BreakerWinsBiased q rem (breakerSteps H ys) false) :
      BreakerWinsBiased q board H true
  | maker_move (board : List Nat) (H : List (List Nat))
      (hwin : ∀ e, e ∈ H → e ≠ [])
      (hnext : ∀ x, x ∈ board →
        BreakerWinsBiased q (board.filter (· != x)) (makerStep H x) true) :
      BreakerWinsBiased q board H false

/-- **General Biased `(1 : q)` Beck / Erdős–Selfridge Theorem (Breaker-First):**
For ANY `k`, ANY bias `q ≥ 1`, ANY duplicate-free board, and ANY valid hypergraph `H` (`|e| ≤ k`):
if `potential (q + 1) k H < (q + 1) ^ k`, then Breaker unconditionally wins! -/
theorem biased_erdos_selfridge_breaker_first (q k : Nat) (hq : 1 ≤ q) :
    ∀ (n : Nat) (board : List Nat) (H : List (List Nat)),
      board.length ≤ n → board.Nodup → ValidHypergraph k H →
      potential (q + 1) k H < (q + 1) ^ k →
      BreakerWinsBiased q board H true := by
  intro n
  induction n with
  | zero =>
    intro board H hlen _ _ hpot
    cases board with
    | nil => exact BreakerWinsBiased.empty_board H true (no_empty_of_potential_lt _ _ H hpot)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro board H hlen hnd hval hpot
    cases board with
    | nil => exact BreakerWinsBiased.empty_board H true (no_empty_of_potential_lt _ _ H hpot)
    | cons v vs =>
      have hgm_props := greedyMoves_properties (q + 1) k q (v :: vs) H hnd
      rcases hgm : greedyMoves (q + 1) k q (v :: vs) H with ⟨ys, rem⟩
      rw [hgm] at hgm_props
      rcases hgm_props with ⟨hrem_nd, hys_nd, hys_sub, hrem_sub, hdisj, hcov, hys_len, hrem_len, hpot_bound⟩
      have hnoE_H : ∀ e, e ∈ H → e ≠ [] := no_empty_of_potential_lt _ _ H hpot
      apply BreakerWinsBiased.breaker_move (v :: vs) H ys rem hnoE_H hys_nd hys_sub hrem_sub hdisj hcov hys_len hrem_len
      -- Now it is Maker's turn on (rem, H' := breakerSteps H ys)
      let H' := breakerSteps H ys
      have hpot_H' : potential (q + 1) k H' ≤ potential (q + 1) k H := by
        suffices ∀ (L : List Nat) (G : List (List Nat)),
            potential (q + 1) k (breakerSteps G L) ≤ potential (q + 1) k G from this ys H
        intro L
        induction L with
        | nil => intro G; exact Nat.le_refl _
        | cons u us ihu =>
          intro G
          have h1 := potential_breakerStep_add_vdeg (q + 1) k G u
          exact Nat.le_trans (ihu (breakerStep G u)) (by omega)
      have hnoE_H' : ∀ e, e ∈ H' → e ≠ [] :=
        no_empty_of_potential_lt _ _ H' (Nat.lt_of_le_of_lt hpot_H' hpot)
      apply BreakerWinsBiased.maker_move rem H' hnoE_H'
      intro x hx
      -- Potential after Maker's move x is ≤ potential H < (q+1)^k!
      have hpot_after : potential (q + 1) k (makerStep H' x) < (q + 1) ^ k := by
        have hval' : ValidHypergraph k H' := valid_breakerSteps hval ys
        rw [potential_makerStep_eq q k H' x hval' hnoE_H']
        have hbound_x := hpot_bound x hx
        exact Nat.lt_of_le_of_lt hbound_x hpot
      have hrem_filt_len : (rem.filter (· != x)).length ≤ n := by
        have hlt := length_filter_ne_lt hx
        have hys_pos : 1 ≤ ys.length := by
          rw [hys_len]; simp only [List.length_cons]; omega
        omega
      exact ih (rem.filter (· != x)) (makerStep H' x)
        hrem_filt_len (hrem_nd.filter _) (valid_makerStep (valid_breakerSteps hval ys) x) hpot_after

/-- **General Biased `(1 : q)` Beck / Erdős–Selfridge Theorem (Maker-First):**
If `potential (q + 1) k H < (q + 1) ^ (k - 1)` (`k ≥ 1`, `q ≥ 1`), then Breaker unconditionally
wins even when Maker moves first! -/
theorem biased_erdos_selfridge_maker_first (q k : Nat) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (board : List Nat) (H : List (List Nat))
    (hnd : board.Nodup) (hval : ValidHypergraph k H)
    (hpot : potential (q + 1) k H < (q + 1) ^ (k - 1)) :
    BreakerWinsBiased q board H false := by
  have hpow : (q + 1) ^ k = (q + 1) * (q + 1) ^ (k - 1) := by
    calc (q + 1) ^ k = (q + 1) ^ (k - 1 + 1) := by rw [show k - 1 + 1 = k by omega]
      _ = (q + 1) * (q + 1) ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpot_lt_k : potential (q + 1) k H < (q + 1) ^ k := by
    have hpos : 1 ≤ (q + 1) ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    rw [hpow]
    have : (q + 1) ^ (k - 1) ≤ (q + 1) * (q + 1) ^ (k - 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hnoE : ∀ e, e ∈ H → e ≠ [] := no_empty_of_potential_lt _ _ H hpot_lt_k
  apply BreakerWinsBiased.maker_move board H hnoE
  intro x _
  -- Maker's first move multiplies potential by at most (q + 1):
  -- vdeg H x ≤ potential H, so potential (makerStep H x) = potential H + q * vdeg H x ≤ (q + 1) * potential H < (q + 1)^k!
  have hvdeg_le : vdeg (q + 1) k H x ≤ potential (q + 1) k H := by
    have := potential_breakerStep_add_vdeg (q + 1) k H x
    omega
  have hpot_after : potential (q + 1) k (makerStep H x) < (q + 1) ^ k := by
    rw [potential_makerStep_eq q k H x hval hnoE]
    have hmul : potential (q + 1) k H + q * vdeg (q + 1) k H x ≤ (q + 1) * potential (q + 1) k H := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have : q * vdeg (q + 1) k H x ≤ q * potential (q + 1) k H := Nat.mul_le_mul_left q hvdeg_le
      omega
    have hstrict : (q + 1) * potential (q + 1) k H < (q + 1) * (q + 1) ^ (k - 1) :=
      Nat.mul_lt_mul_of_pos_left hpot (by omega)
    omega
  exact biased_erdos_selfridge_breaker_first q k hq
    (board.filter (· != x)).length (board.filter (· != x)) (makerStep H x)
    (Nat.le_refl _) (hnd.filter _) (valid_makerStep hval x) hpot_after

/-! ## Part III: Specialization to the `k`-AP Hypergraph on `[0, N)` for ALL `N, k, q` -/

/-- The `k`-term arithmetic progression `[a, a + d, …, a + (k - 1) * d]`. -/
def mkAP (a d k : Nat) : List Nat :=
  (List.range k).map (fun i => a + i * d)

/-- All nontrivial `k`-APs (`d ≥ 1`) inside `[0, N)`. -/
def allKAPs (N k : Nat) : List (List Nat) :=
  ((List.range N).flatMap (fun d0 =>
    let d := d0 + 1
    let cnt := if (k - 1) * d < N then N - (k - 1) * d else 0
    (List.range cnt).map (fun a => mkAP a d k)))

private theorem mkAP_nodup (a d k : Nat) (hd : 1 ≤ d) : (mkAP a d k).Nodup := by
  unfold mkAP
  have hnd : (List.range k).Nodup := List.nodup_range
  suffices ∀ l : List Nat, l.Nodup → (l.map (fun i => a + i * d)).Nodup from this _ hnd
  intro l hl
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have h := List.nodup_cons.1 hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, heq⟩
    have hxy : y * d = x * d := by omega
    have : y = x := Nat.eq_of_mul_eq_mul_right hd hxy
    exact h.1 (this ▸ hy)

theorem allKAPs_valid (N k : Nat) : ValidHypergraph k (allKAPs N k) := by
  intro e he
  unfold allKAPs at he
  rw [List.mem_flatMap] at he
  rcases he with ⟨d0, _, he2⟩
  rw [List.mem_map] at he2
  rcases he2 with ⟨a, _, rfl⟩
  exact ⟨mkAP_nodup a (d0 + 1) k (Nat.succ_le_succ (Nat.zero_le _)), by simp [mkAP]⟩

theorem allKAPs_potential_eq (b N k : Nat) :
    potential b k (allKAPs N k) = (allKAPs N k).length := by
  have hall : ∀ e, e ∈ allKAPs N k → edgeWeight b k e = 1 := by
    intro e he
    unfold allKAPs at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨d0, _, he2⟩
    rw [List.mem_map] at he2
    rcases he2 with ⟨a, _, rfl⟩
    simp [edgeWeight, mkAP]
  suffices ∀ H : List (List Nat), (∀ e, e ∈ H → edgeWeight b k e = 1) →
      potential b k H = H.length from this _ hall
  intro H hH
  induction H with
  | nil => rfl
  | cons e es ih =>
    simp only [potential, listSum, List.length_cons] at ih ⊢
    rw [hH e (List.mem_cons_self ..), ih (fun e' h' => hH e' (List.mem_cons_of_mem e h'))]
    omega

/-- Exact count bound for `k`-APs in `[0, N)`: `2 * (k - 1) * |AP_k(N)| ≤ N * (N - 1)` for `k ≥ 2`. -/
theorem kap_count_upper (N k : Nat) (hk : 2 ≤ k) :
    2 * (k - 1) * (allKAPs N k).length ≤ N * (N - 1) := by
  -- Helper: sum of (N - (k-1)*d) for d = 1..M satisfies 2*(k-1)*sum ≤ N*(N-1)
  have hlen : ∀ (m : Nat),
      ((List.range m).flatMap (fun d0 =>
        let d := d0 + 1
        let cnt := if (k - 1) * d < N then N - (k - 1) * d else 0
        (List.range cnt).map (fun a => mkAP a d k))).length =
      listSum (List.range m) (fun d0 =>
        if (k - 1) * (d0 + 1) < N then N - (k - 1) * (d0 + 1) else 0) := by
    intro m
    suffices ∀ l : List Nat,
        (l.flatMap (fun d0 =>
          let d := d0 + 1
          let cnt := if (k - 1) * d < N then N - (k - 1) * d else 0
          (List.range cnt).map (fun a => mkAP a d k))).length =
        listSum l (fun d0 =>
          if (k - 1) * (d0 + 1) < N then N - (k - 1) * (d0 + 1) else 0) from this _
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, listSum, ih]
  unfold allKAPs
  rw [hlen N]
  -- Let s = k - 1 ≥ 1. Prove by strong induction on N that
  -- 2 * s * ∑_{d0=0}^{m-1} max(0, N - s*(d0+1)) ≤ N * (N - 1) for ALL m!
  let s := k - 1
  have hs : 1 ≤ s := by omega
  suffices hgen : ∀ (n m : Nat),
      2 * s * listSum (List.range m) (fun d0 => if s * (d0 + 1) < n then n - s * (d0 + 1) else 0) ≤
      n * (n - 1) from hgen N N
  intro n
  -- Strong induction on n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m
    by_cases hns : n ≤ s
    · -- Every term is 0!
      have hzero : listSum (List.range m) (fun d0 => if s * (d0 + 1) < n then n - s * (d0 + 1) else 0) = 0 := by
        suffices ∀ l : List Nat,
            listSum l (fun d0 => if s * (d0 + 1) < n then n - s * (d0 + 1) else 0) = 0 from this _
        intro l
        induction l with
        | nil => rfl
        | cons x xs ihx =>
          have hnot : ¬ (s * (x + 1) < n) := by
            have : s ≤ s * (x + 1) := Nat.le_mul_of_pos_right s (by omega)
            omega
          simp [listSum, hnot, ihx]
      rw [hzero, Nat.mul_zero]
      exact Nat.zero_le _
    · -- n > s: peel off d0 = 0 (gives n - s) and shift remaining terms to n' = n - s!
      cases m with
      | zero => simp [listSum]
      | succ m' =>
        -- List.range (m' + 1) = 0 :: (List.range m').map (· + 1)
        have hrange_eq : List.range (m' + 1) = 0 :: (List.range m').map (· + 1) := by
          clear ih hns
          induction m' with
          | zero => rfl
          | succ j ihj =>
            rw [List.range_succ, List.range_succ (n := j), List.map_append, List.map_singleton,
                ← List.cons_append, ← ihj, List.range_succ]
        rw [hrange_eq, listSum]
        have hsum_map : ∀ (l : List Nat) (f : Nat → Nat),
            listSum (l.map (· + 1)) f = listSum l (fun i => f (i + 1)) := by
          intro l f
          induction l with
          | nil => rfl
          | cons a as iha => simp [listSum, iha]
        rw [hsum_map]
        have h0_lt : s * (0 + 1) < n := by omega
        have hs_lt_n : s < n := by omega
        simp only [Nat.zero_add, Nat.mul_one, hs_lt_n, ite_true]
        -- Each shifted term: s*(i+2) < n ↔ s*(i+1) < n - s, and n - s*(i+2) = (n - s) - s*(i+1)!
        have hshift : listSum (List.range m') (fun i => if s * (i + 1 + 1) < n then n - s * (i + 1 + 1) else 0) =
            listSum (List.range m') (fun i => if s * (i + 1) < n - s then (n - s) - s * (i + 1) else 0) := by
          suffices ∀ l : List Nat,
              listSum l (fun i => if s * (i + 1 + 1) < n then n - s * (i + 1 + 1) else 0) =
              listSum l (fun i => if s * (i + 1) < n - s then (n - s) - s * (i + 1) else 0) from this _
          intro l
          induction l with
          | nil => rfl
          | cons a as iha =>
            simp only [listSum, iha]
            have hmul : s * (a + 1 + 1) = s * (a + 1) + s := by rw [Nat.mul_add, Nat.mul_one]
            rw [hmul]
            by_cases hc : s * (a + 1) + s < n
            · have hc' : s * (a + 1) < n - s := by omega
              simp [hc, hc']; omega
            · have hc' : ¬ (s * (a + 1) < n - s) := by omega
              simp [hc, hc']
        rw [hshift]
        have hih := ih (n - s) (by omega) m'
        -- Now 2*s*((n - s) + sum') = 2*s*(n - s) + 2*s*sum' ≤ 2*s*(n - s) + (n - s)*(n - s - 1) ≤ n*(n - 1)!
        have halg : 2 * s * (n - s) + (n - s) * (n - s - 1) ≤ n * (n - 1) := by
          have hs_sq : s ≤ s * s := Nat.le_mul_of_pos_right s hs
          have h1 : 2 * s * (n - s) + (n - s) * (n - s - 1) = (n - s) * (n + s - 1) := by
            rw [Nat.mul_comm (2 * s) (n - s), ← Nat.mul_add]
            congr 1; omega
          rw [h1]
          have h2 : (n - s) * (n + s - 1) + s * s = n * (n - 1) + s := by
            have hn1 : (n - s) + s = n := by omega
            have hns1 : n + s - 1 = (n - 1) + s := by omega
            have h3 : (n - s) * (n - 1) + s * (n - 1) = n * (n - 1) := by
              rw [← Nat.add_mul, hn1]
            have h4 : (n - s) * s + s * s = s * n := by
              rw [← Nat.add_mul, hn1, Nat.mul_comm]
            have h5 : s * (n - 1) + s = s * n := by
              calc s * (n - 1) + s = s * (n - 1) + s * 1 := by rw [Nat.mul_one]
                _ = s * ((n - 1) + 1) := (Nat.mul_add s (n - 1) 1).symm
                _ = s * n := by rw [show (n - 1) + 1 = n by omega]
            rw [hns1, Nat.mul_add]
            omega
          omega
        rw [Nat.mul_add]
        omega

/-- **Area 9 Main Theorem (`biased_kap_maker_first_breaker_wins`):**
For EVERY `N : Nat`, EVERY `k ≥ 3`, and EVERY integer bias `q ≥ 1`:
whenever `N * (N - 1) < 2 * (k - 1) * (q + 1) ^ (k - 1)`, Breaker unconditionally wins
the Maker-first `(1 : q)` biased `k`-AP Maker–Breaker game on `[0, N)`! -/
theorem biased_kap_maker_first_breaker_wins (N k q : Nat)
    (hk : 3 ≤ k) (hq : 1 ≤ q)
    (hcond : N * (N - 1) < 2 * (k - 1) * (q + 1) ^ (k - 1)) :
    BreakerWinsBiased q (List.range N) (allKAPs N k) false := by
  apply biased_erdos_selfridge_maker_first q k hq (by omega)
    (List.range N) (allKAPs N k) List.nodup_range (allKAPs_valid N k)
  rw [allKAPs_potential_eq]
  have hup := kap_count_upper N k (by omega)
  have hpos : 0 < 2 * (k - 1) := by omega
  have hmul_lt : 2 * (k - 1) * (allKAPs N k).length < 2 * (k - 1) * (q + 1) ^ (k - 1) :=
    Nat.lt_of_le_of_lt hup hcond
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

end TenFrontiers.BiasedMakerBreaker
