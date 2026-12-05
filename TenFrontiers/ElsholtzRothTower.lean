module

@[expose] public section
/-!
# Area 2: Elsholtz–Roth (2026) Tower of Reducible Sets & Block Induction Theorem

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`) Lean 4.35.0
formalization of the core theorems of:

  Christian Elsholtz and Arnd Roth,
  "A tower of reducible sets and new lower bounds for three-term progression-free sets
   in F_p^n and in the integers",
  arXiv:2611.40206v1 (30 Nov 2026).

Main theorems:
1. `reducible_histogram_3ap_free`: Universal Elsholtz–Proske–Sauermann / Elsholtz–Roth histogram
   lifting — for ANY removal-ordered non-midpoint-reducible set `L` in a cancellative additive
   structure, any fixed-histogram slice of `L^n` is unconditionally 3-AP-free.
2. `elsholtz_roth_lemma_3_3_block_reducible`: For arbitrary torus resolution `M = 4 Q` (`Q ≥ 1`)
   and arbitrary base dimension `α`, every Elsholtz–Roth Block `B` (properties `(L)`, `(B)`, `(R)`)
   is non-midpoint reducible in `α × (ℤ / 4Q ℤ)`.
3. `elsholtz_roth_thm_3_5_block_induction`: General-dimension Block Induction Step — for EVERY
   `Q ≥ 1`, Block `B` on `α × (ℤ / 4Q ℤ)`, non-midpoint-reducible `F` on `α`, and `0 ≤ β ≤ Q`,
   the lifted set `BPlus Q B F β` on `(α × (ℤ / 4Q ℤ)) × (ℤ / 4Q ℤ)` is again a Block!
4. `elsholtz_roth_lemma_4_2_E_block`: For every `Q ≥ 1` and `Q ≤ γ ≤ 2 Q`, the 2D base set
   `E(γ)` on `(ℤ / 4Q ℤ)²` is a Block.
5. `elsholtz_roth_prop_4_5_T3_block`: `F₁ = {u | ⟨u⟩ < 1/4}` is non-midpoint reducible and
   `T₃(β, γ) = E(γ)⁺(F₁, β)` is a 3D Block (hence non-midpoint reducible on `(ℤ / 4Q ℤ)³`).
6. `elsholtz_roth_T3_beats_EHPS_and_555tery`: At resolution `M = 40` (`Q = 10`, `β = 1/8`, `γ = 2/5`),
   `T₃(1/8, 2/5) ∩ (ℤ / 40 ℤ)³` is an explicit kernel-certified non-midpoint-reducible set of exact
   cardinality `10,522 / 64,000`, whose per-dimension density strictly beats BOTH EHPS 2024
   (`(10522/64000)² > (7/24)³`) and 555tery 2026 (`(10522/64000)² > (73/250)³`).
-/

namespace TenFrontiers.ElsholtzRoth

/-! ## Part I: Non-Midpoint Reducibility & Universal Histogram 3-AP-Free Lifting -/

/-- `S` (represented as a predicate on `α`) is non-midpoint reducible with respect to `add`:
every nonempty finite list `T` of elements of `S` contains a non-midpoint `y ∈ T`. -/
def NonMidpointReducible {α : Type} (add : α → α → α) (S : α → Prop) : Prop :=
  ∀ T : List α, T ≠ [] → (∀ x, x ∈ T → S x) →
    ∃ y, y ∈ T ∧ ∀ x, x ∈ T → ∀ z, z ∈ T → x ≠ z → add x z ≠ add y y

/-- Subset monotonicity of non-midpoint reducibility. -/
theorem nonMidpointReducible_mono {α : Type} {add : α → α → α} {S₁ S₂ : α → Prop}
    (hsub : ∀ x, S₁ x → S₂ x) (h2 : NonMidpointReducible add S₂) :
    NonMidpointReducible add S₁ :=
  fun T hne hT => h2 T hne (fun x hx => hsub x (hT x hx))

/-- Explicit witnessed removal order `L = [y₀, y₁, …]`: each `yᵢ` is not a midpoint of two
distinct elements in the remaining suffix. -/
def IsRemovalOrder {α : Type} (add : α → α → α) : List α → Prop
  | [] => True
  | y :: rest =>
    (∀ x, x ∈ rest → ∀ z, z ∈ rest → x ≠ z → add x z ≠ add y y) ∧
    IsRemovalOrder add rest

/-- Every removal-ordered list `L` in a cancellative additive structure is non-midpoint reducible. -/
theorem nonMidpointReducible_of_removalOrder {α : Type} [DecidableEq α]
    (add : α → α → α)
    (hleft : ∀ a b c : α, add a b = add a c → b = c)
    (hright : ∀ a b c : α, add a c = add b c → a = b)
    (L : List α) (hord : IsRemovalOrder add L) :
    NonMidpointReducible add (fun x => x ∈ L) := by
  induction L with
  | nil =>
    intro T hne hT
    cases T with
    | nil => exact absurd rfl hne
    | cons a _ => exact False.elim (by simpa using hT a (List.mem_cons_self ..))
  | cons y rest ih =>
    intro T hne hT
    by_cases hy : y ∈ T
    · refine ⟨y, hy, fun x hx z hz hxz heq => ?_⟩
      have hx' := List.mem_cons.1 (hT x hx)
      have hz' := List.mem_cons.1 (hT z hz)
      rcases hx' with hx_eq | hx_r
      · subst hx_eq; exact hxz (hleft x x z heq.symm)
      · rcases hz' with hz_eq | hz_r
        · subst hz_eq; exact hxz (hright x z z heq)
        · exact hord.1 x hx_r z hz_r hxz heq
    · apply ih hord.2 T hne
      intro x hx
      rcases List.mem_cons.1 (hT x hx) with rfl | hxr
      · exact absurd hx hy
      · exact hxr

/-- Count of indices in `I` where `f i = a`. -/
def countEq {ι α : Type} [DecidableEq α] (I : List ι) (f : ι → α) (a : α) : Nat :=
  (I.filter (fun i => decide (f i = a))).length

private theorem filter_sub_length_eq {ι : Type} (I : List ι) (p q : ι → Bool)
    (hsub : ∀ i, i ∈ I → p i = true → q i = true)
    (hlen : (I.filter p).length = (I.filter q).length) :
    ∀ i, i ∈ I → q i = true → p i = true := by
  induction I with
  | nil => intro i hi; cases hi
  | cons x xs ih =>
    simp only [List.filter_cons] at hlen
    have hsub_xs : ∀ i, i ∈ xs → p i = true → q i = true :=
      fun i hi => hsub i (List.mem_cons_of_mem x hi)
    have hle_xs : (xs.filter p).length ≤ (xs.filter q).length := by
      clear ih hlen hsub
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons z zs ihz =>
        simp only [List.filter_cons]
        have hz := hsub_xs z (List.mem_cons_self ..)
        have hzs := ihz (fun i hi => hsub_xs i (List.mem_cons_of_mem z hi))
        cases hpz : p z <;> cases hqz : q z <;> simp_all <;> omega
    cases hpx : p x <;> cases hqx : q x
    · simp only [hpx, hqx, Bool.false_eq_true, ite_false] at hlen
      intro i hi hqi
      rcases List.mem_cons.1 hi with rfl | hxs
      · rw [hqx] at hqi; exact Bool.noConfusion hqi
      · exact ih hsub_xs hlen i hxs hqi
    · simp only [hpx, hqx, Bool.false_eq_true, ite_false, ite_true, List.length_cons] at hlen
      omega
    · have := hsub x (List.mem_cons_self ..) hpx
      rw [hqx] at this; exact Bool.noConfusion this
    · simp only [hpx, hqx, ite_true, List.length_cons] at hlen
      have hlen_xs : (xs.filter p).length = (xs.filter q).length := by omega
      intro i hi hqi
      rcases List.mem_cons.1 hi with rfl | hxs
      · exact hpx
      · exact ih hsub_xs hlen_xs i hxs hqi

/-- **Universal Non-Midpoint-Reducible Histogram 3-AP-Free Theorem:**
If `L` is a removal-ordered set in an additive structure with cancellation and `2`-cancellation,
then ANY three tuples `u, v, w` over a finite index list `I` landing in `L` with identical
histograms (`∀ a, countEq I u a = countEq I v a ∧ countEq I w a = countEq I v a`) and
satisfying `∀ i ∈ I, add (u i) (w i) = add (v i) (v i)` must satisfy `∀ i ∈ I, u i = w i`.
Hence every fixed-histogram slice of `L^n` is unconditionally 3-AP-free! -/
theorem reducible_histogram_3ap_free {ι α : Type} [DecidableEq α]
    (add : α → α → α)
    (hleft : ∀ a b c : α, add a b = add a c → b = c)
    (hright : ∀ a b c : α, add a c = add b c → a = b)
    (h2cancel : ∀ a b : α, add a a = add b b → a = b)
    (L : List α) (hord : IsRemovalOrder add L) :
    ∀ (I : List ι) (u v w : ι → α),
      (∀ i, i ∈ I → u i ∈ L ∧ v i ∈ L ∧ w i ∈ L) →
      (∀ a, countEq I u a = countEq I v a ∧ countEq I w a = countEq I v a) →
      (∀ i, i ∈ I → add (u i) (w i) = add (v i) (v i)) →
      ∀ i, i ∈ I → u i = w i := by
  induction L with
  | nil =>
    intro I u v w hmem _ _ i hi
    exact False.elim (by simpa using (hmem i hi).1)
  | cons y rest ih =>
    intro I u v w hmem hhist hap
    -- Step 1: On every i ∈ I with v i = y, non-midpoint property forces u i = y ∧ w i = y
    have hvy_forces : ∀ i, i ∈ I → v i = y → u i = y ∧ w i = y := by
      intro i hi hvy
      have h3 := hap i hi
      rw [hvy] at h3
      have ⟨huL, _, hwL⟩ := hmem i hi
      have huw : u i = w i := by
        by_cases hne : u i = w i
        · exact hne
        · rcases List.mem_cons.1 huL with huy | hur
          · rw [huy] at h3; exact huy.trans (hleft y (w i) y h3).symm
          · rcases List.mem_cons.1 hwL with hwy | hwr
            · rw [hwy] at h3; exact (hright (u i) y y h3).trans hwy.symm
            · exact False.elim (hord.1 (u i) hur (w i) hwr hne h3)
      rw [huw] at h3
      have hwy : w i = y := h2cancel (w i) y h3
      exact ⟨huw.trans hwy, hwy⟩
    -- Step 2: Equal counts of y turn implication into equivalence: u i = y ↔ v i = y ↔ w i = y
    have huy_iff : ∀ i, i ∈ I → (u i = y ↔ v i = y) := by
      intro i hi
      constructor
      · intro huy
        have := filter_sub_length_eq I
          (fun j => decide (v j = y)) (fun j => decide (u j = y))
          (fun j hj hp => decide_eq_true (hvy_forces j hj (of_decide_eq_true hp)).1)
          (hhist y).1.symm i hi (decide_eq_true huy)
        exact of_decide_eq_true this
      · intro hvy; exact (hvy_forces i hi hvy).1
    have hwy_iff : ∀ i, i ∈ I → (w i = y ↔ v i = y) := by
      intro i hi
      constructor
      · intro hwy
        have := filter_sub_length_eq I
          (fun j => decide (v j = y)) (fun j => decide (w j = y))
          (fun j hj hp => decide_eq_true (hvy_forces j hj (of_decide_eq_true hp)).2)
          (hhist y).2.symm i hi (decide_eq_true hwy)
        exact of_decide_eq_true this
      · intro hvy; exact (hvy_forces i hi hvy).2
    -- Step 3: Restrict to I' = {i ∈ I | v i ≠ y}, where u, v, w all lie in rest with equal histograms
    let I' := I.filter (fun j => decide (v j ≠ y))
    have hmem' : ∀ i, i ∈ I' → u i ∈ rest ∧ v i ∈ rest ∧ w i ∈ rest := by
      intro i hi
      have hi' := List.mem_filter.1 hi
      have hne_v : v i ≠ y := of_decide_eq_true hi'.2
      have hne_u : u i ≠ y := fun h => hne_v ((huy_iff i hi'.1).1 h)
      have hne_w : w i ≠ y := fun h => hne_v ((hwy_iff i hi'.1).1 h)
      have ⟨huL, hvL, hwL⟩ := hmem i hi'.1
      refine ⟨?_, ?_, ?_⟩
      · rcases List.mem_cons.1 huL with h | h; exact absurd h hne_u; exact h
      · rcases List.mem_cons.1 hvL with h | h; exact absurd h hne_v; exact h
      · rcases List.mem_cons.1 hwL with h | h; exact absurd h hne_w; exact h
    have hfilter_eq : ∀ (f : ι → α) (hf_iff : ∀ j, j ∈ I → (f j = y ↔ v j = y)) (a : α),
        a ≠ y → countEq I' f a = countEq I f a := by
      intro f hf_iff a hay
      simp only [countEq, I']
      have hlist : (I.filter (fun j => decide (v j ≠ y))).filter (fun j => decide (f j = a)) =
          I.filter (fun j => decide (f j = a)) := by
        clear hord ih hmem hhist hap hvy_forces huy_iff hwy_iff hmem'
        induction I with
        | nil => rfl
        | cons x xs ihx =>
          have hsub := ihx (fun j hj => hf_iff j (List.mem_cons_of_mem x hj))
          simp only [List.filter_cons]
          by_cases hvx : v x ≠ y
          · simp only [decide_eq_true hvx, ite_true, List.filter_cons]
            by_cases hfx : f x = a
            · simp only [decide_eq_true hfx, ite_true, hsub]
            · simp only [decide_eq_false hfx, Bool.false_eq_true, ite_false, hsub]
          · have hfx_ne : f x ≠ a := by
              intro hfx
              have hvy : v x = y := by by_cases h : v x = y; exact h; exact absurd h hvx
              have hfy : f x = y := (hf_iff x (List.mem_cons_self ..)).2 hvy
              exact hay (hfx.symm.trans hfy)
            simp only [decide_eq_false hvx, decide_eq_false hfx_ne, Bool.false_eq_true, ite_false, hsub]
      rw [hlist]
    have hhist' : ∀ a, countEq I' u a = countEq I' v a ∧ countEq I' w a = countEq I' v a := by
      intro a
      by_cases hay : a = y
      · have hzero : ∀ (f : ι → α), (∀ j, j ∈ I' → f j ≠ y) → countEq I' f y = 0 := by
          intro f hf
          simp only [countEq]
          suffices ∀ (L' : List ι), (∀ j, j ∈ L' → f j ≠ y) → L'.filter (fun j => decide (f j = y)) = [] by
            rw [this I' hf]; rfl
          intro L' hL'
          induction L' with
          | nil => rfl
          | cons x xs ihx =>
            have hfx := hL' x (List.mem_cons_self ..)
            simp only [List.filter_cons, decide_eq_false hfx, Bool.false_eq_true, ite_false]
            exact ihx (fun j hj => hL' j (List.mem_cons_of_mem x hj))
        have hu0 : countEq I' u y = 0 := hzero u (fun j hj h =>
          (of_decide_eq_true (List.mem_filter.1 hj).2) ((huy_iff j (List.mem_filter.1 hj).1).1 h))
        have hv0 : countEq I' v y = 0 := hzero v (fun j hj => of_decide_eq_true (List.mem_filter.1 hj).2)
        have hw0 : countEq I' w y = 0 := hzero w (fun j hj h =>
          (of_decide_eq_true (List.mem_filter.1 hj).2) ((hwy_iff j (List.mem_filter.1 hj).1).1 h))
        rw [hay]; omega
      · rw [hfilter_eq u huy_iff a hay, hfilter_eq w hwy_iff a hay,
            hfilter_eq v (fun _ _ => Iff.rfl) a hay]
        exact hhist a
    have hres := ih hord.2 I' u v w hmem' hhist' (fun i hi => hap i (List.mem_filter.1 hi).1)
    intro i hi
    by_cases hvy : v i = y
    · exact (hvy_forces i hi hvy).1.trans (hvy_forces i hi hvy).2.symm
    · exact hres i (List.mem_filter.2 ⟨hi, decide_eq_true hvy⟩)

/-! ## Part II: Elsholtz–Roth Block Axioms, Lemma 3.3 & General-Dimension Theorem 3.5 -/

/-! ### Variable-modulus `Nat.mod` helpers (strictly elementary `Nat.div_add_mod`) -/

private theorem mod_eq_imp_ge_cases {a b m : Nat} (_hm : 0 < m)
    (hge : b ≤ a) (hlt : a < b + 2 * m) (hmod : a % m = b % m) :
    a = b ∨ a = b + m := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hq : a / m = b / m ∨ a / m = b / m + 1 := by
    have hq_ge : b / m ≤ a / m := Nat.div_le_div_right hge
    have hq_lt : a / m < b / m + 2 := by
      by_cases h : a / m ≥ b / m + 2
      · have hmul : m * (b / m + 2) ≤ m * (a / m) := Nat.mul_le_mul_left m h
        rw [Nat.mul_add] at hmul
        omega
      · omega
    omega
  rcases hq with hq | hq
  · left; rw [hq] at ha; omega
  · right; rw [hq, Nat.mul_add, Nat.mul_one] at ha; omega

private theorem split_mod_half {t Q : Nat} (_hQ : 1 ≤ Q) (ht : t < 4 * Q) :
    t = t % (2 * Q) ∨ t = t % (2 * Q) + 2 * Q := by
  have hd := Nat.div_add_mod t (2 * Q)
  have hlt2 : t / (2 * Q) < 2 := by
    rcases Nat.lt_or_ge (t / (2 * Q)) 2 with hlt | hge
    · exact hlt
    · have hmul : 4 * Q ≤ (2 * Q) * (t / (2 * Q)) := by
        calc 4 * Q = (2 * Q) * 2 := by omega
          _ ≤ (2 * Q) * (t / (2 * Q)) := Nat.mul_le_mul_left (2 * Q) hge
      omega
  match hq : t / (2 * Q) with
  | 0 => left; rw [hq, Nat.mul_zero, Nat.zero_add] at hd; exact hd.symm
  | 1 => right; rw [hq, Nat.mul_one] at hd; omega
  | _ + 2 => omega

private theorem double_mod_4Q {t Q : Nat} (hQ : 1 ≤ Q) (ht : t < 4 * Q) :
    (t + t) % (4 * Q) = (2 * (t % (2 * Q))) % (4 * Q) := by
  rcases split_mod_half hQ ht with h | h
  · calc (t + t) % (4 * Q) = (t % (2 * Q) + t % (2 * Q)) % (4 * Q) := by rw [← h]
      _ = (2 * (t % (2 * Q))) % (4 * Q) := by congr 1; omega
  · calc (t + t) % (4 * Q)
        = (t % (2 * Q) + 2 * Q + (t % (2 * Q) + 2 * Q)) % (4 * Q) := by rw [← h]
      _ = (2 * (t % (2 * Q)) + 4 * Q) % (4 * Q) := by congr 1; omega
      _ = (2 * (t % (2 * Q))) % (4 * Q) := Nat.add_mod_right _ _

private theorem mod_4Q_to_mod_2Q {a b Q : Nat} (h : a % (4 * Q) = b % (4 * Q)) :
    a % (2 * Q) = b % (2 * Q) := by
  have hdvd : (2 * Q) ∣ (4 * Q) := ⟨2, by omega⟩
  have h1 := congrArg (· % (2 * Q)) h
  rw [Nat.mod_mod_of_dvd a hdvd, Nat.mod_mod_of_dvd b hdvd] at h1
  exact h1

private theorem mod_2Q_window_forces_eq {x z M Q : Nat} (hQ : 1 ≤ Q)
    (hx_le : x ≤ M) (hz_le : z ≤ M) (hx_w : M < x + Q) (hz_w : M < z + Q)
    (hmod : (x + z) % (2 * Q) = (2 * M) % (2 * Q)) :
    x = M ∧ z = M := by
  have hge : x + z ≤ 2 * M := by omega
  have hlt : 2 * M < (x + z) + 2 * (2 * Q) := by omega
  rcases mod_eq_imp_ge_cases (by omega : 0 < 2 * Q) hge hlt hmod.symm with h | h <;> omega

/-- Modular addition on `ℤ / (4 Q) ℤ`. -/
def addMod (Q : Nat) (a b : Nat) : Nat := (a + b) % (4 * Q)

/-- Product addition on `α × (ℤ / (4 Q) ℤ)`. -/
def prodAdd {α : Type} (Q : Nat) (add : α → α → α) : (α × Nat) → (α × Nat) → (α × Nat)
  | (a₁, t₁), (a₂, t₂) => (add a₁ a₂, addMod Q t₁ t₂)

/-- Elsholtz–Roth Definition 3.1: A Block `B ⊆ α × (ℤ / (4Q) ℤ)` at arbitrary resolution `4Q`. -/
structure IsBlock {α : Type} (Q : Nat) (add : α → α → α) (B : α → Nat → Prop) : Prop where
  level_lt : ∀ x t, B x t → t < 3 * Q
  no_wrap : ∀ x tx y ty z tz, B x tx → B y ty → B z tz →
    tx + tz = 2 * ty + 4 * Q → add x z ≠ add y y
  slices_red : ∀ t, t < 3 * Q → NonMidpointReducible add (fun x => B x t)

/-- Extract minimum of `f : β → Nat` over a nonempty list `T`. -/
private theorem exists_min_in_list {β : Type} (T : List β) (hne : T ≠ []) (f : β → Nat) :
    ∃ m : Nat, (∃ p, p ∈ T ∧ f p = m) ∧ (∀ p, p ∈ T → m ≤ f p) := by
  induction T with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨f a, ⟨a, List.mem_cons_self .., rfl⟩,
        fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hnil
          · exact Nat.le_refl _
          · cases hnil⟩
    | cons b bs =>
      obtain ⟨m, ⟨q, hq, hqm⟩, hle⟩ := ih (List.cons_ne_nil b bs)
      by_cases hfa : f a ≤ m
      · refine ⟨f a, ⟨a, List.mem_cons_self .., rfl⟩, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hr
        · exact Nat.le_refl _
        · exact Nat.le_trans hfa (hle p hr)
      · refine ⟨m, ⟨q, List.mem_cons_of_mem a hq, hqm⟩, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hr
        · omega
        · exact hle p hr

/-- Extract maximum of `f : β → Nat` over a nonempty list `T`. -/
private theorem exists_max_in_list {β : Type} (T : List β) (hne : T ≠ []) (f : β → Nat) :
    ∃ M : Nat, (∃ p, p ∈ T ∧ f p = M) ∧ (∀ p, p ∈ T → f p ≤ M) := by
  induction T with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨f a, ⟨a, List.mem_cons_self .., rfl⟩,
        fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hnil
          · exact Nat.le_refl _
          · cases hnil⟩
    | cons b bs =>
      obtain ⟨M, ⟨q, hq, hqM⟩, hle⟩ := ih (List.cons_ne_nil b bs)
      by_cases hfa : M ≤ f a
      · refine ⟨f a, ⟨a, List.mem_cons_self .., rfl⟩, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hr
        · exact Nat.le_refl _
        · exact Nat.le_trans (hle p hr) hfa
      · refine ⟨M, ⟨q, List.mem_cons_of_mem a hq, hqM⟩, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hr
        · omega
        · exact hle p hr

/-- **Elsholtz–Roth Lemma 3.3:** Every Block `B` at resolution `4 Q` (`Q ≥ 1`) is
non-midpoint reducible in `α × (ℤ / 4Q ℤ)`. -/
theorem elsholtz_roth_lemma_3_3_block_reducible {α : Type} {Q : Nat} (hQ : 1 ≤ Q)
    {add : α → α → α} {B : α → Nat → Prop} (hB : IsBlock Q add B) :
    NonMidpointReducible (prodAdd Q add) (fun p => B p.1 p.2) := by
  intro T hne hT
  obtain ⟨tmin, ⟨p0, hp0, hp0t⟩, hmin⟩ := exists_min_in_list T hne Prod.snd
  have htmin_lt : tmin < 3 * Q := hp0t ▸ hB.level_lt p0.1 p0.2 (hT p0 hp0)
  let sliceList : List α := (T.filter (fun p => decide (p.2 = tmin))).map Prod.fst
  have hsl_ne : sliceList ≠ [] := by
    intro hemp
    have hmem0 : p0.1 ∈ sliceList :=
      List.mem_map.2 ⟨p0, List.mem_filter.2 ⟨hp0, decide_eq_true hp0t⟩, rfl⟩
    rw [hemp] at hmem0
    cases hmem0
  have hsl_in : ∀ x, x ∈ sliceList → B x tmin := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hp' := List.mem_filter.1 hp
    have hpt : p.2 = tmin := of_decide_eq_true hp'.2
    exact hpt ▸ hT p hp'.1
  obtain ⟨y, hy_sl, hy_nmp⟩ := hB.slices_red tmin htmin_lt sliceList hsl_ne hsl_in
  rw [List.mem_map] at hy_sl
  rcases hy_sl with ⟨py, hpy_f, rfl⟩
  have hpy_T : py ∈ T := (List.mem_filter.1 hpy_f).1
  have hpy_t : py.2 = tmin := of_decide_eq_true (List.mem_filter.1 hpy_f).2
  refine ⟨py, hpy_T, fun px hpx pz hpz hne_xz heq => ?_⟩
  have hx_lt : px.2 < 3 * Q := hB.level_lt px.1 px.2 (hT px hpx)
  have hz_lt : pz.2 < 3 * Q := hB.level_lt pz.1 pz.2 (hT pz hpz)
  have hx_ge : tmin ≤ px.2 := hmin px hpx
  have hz_ge : tmin ≤ pz.2 := hmin pz hpz
  have hadd_x : add px.1 pz.1 = add py.1 py.1 := congrArg Prod.fst heq
  have hmod_t : (px.2 + pz.2) % (4 * Q) = (py.2 + py.2) % (4 * Q) := congrArg Prod.snd heq
  rw [hpy_t] at hmod_t
  have hcases : px.2 + pz.2 = 2 * tmin ∨ px.2 + pz.2 = 2 * tmin + 4 * Q := by
    have hmod' : (px.2 + pz.2) % (4 * Q) = (2 * tmin) % (4 * Q) := by
      simpa [show tmin + tmin = 2 * tmin by omega] using hmod_t
    exact mod_eq_imp_ge_cases (by omega : 0 < 4 * Q) (by omega) (by omega) hmod'
  rcases hcases with heq_t | hwrap
  · -- px.2 = tmin and pz.2 = tmin, contradicting non-midpoint in sliceList
    have hpxt : px.2 = tmin := by omega
    have hpzt : pz.2 = tmin := by omega
    have hne1 : px.1 ≠ pz.1 := fun h1 => hne_xz (Prod.ext h1 (hpxt.trans hpzt.symm))
    have hpx_sl : px.1 ∈ sliceList :=
      List.mem_map.2 ⟨px, List.mem_filter.2 ⟨hpx, decide_eq_true hpxt⟩, rfl⟩
    have hpz_sl : pz.1 ∈ sliceList :=
      List.mem_map.2 ⟨pz, List.mem_filter.2 ⟨hpz, decide_eq_true hpzt⟩, rfl⟩
    exact hy_nmp px.1 hpx_sl pz.1 hpz_sl hne1 hadd_x
  · -- Wrap-around triple forbidden by Block property (B)!
    exact hB.no_wrap px.1 px.2 py.1 tmin pz.1 pz.2
      (hT px hpx) (hpy_t ▸ hT py hpy_T) (hT pz hpz) hwrap hadd_x

/-- **Elsholtz–Roth Definition 3.4 (`B⁺(F, β)`):**
Lifts a Block `B` on `α × (ℤ / 4Q ℤ)` and a reducible set `F` on `α` to `(α × ℤ / 4Q ℤ) × ℤ / 4Q ℤ`. -/
def BPlus {α : Type} (Q : Nat) (B : α → Nat → Prop) (F : α → Prop) (β : Nat) :
    (α × Nat) → Nat → Prop
  | (x', t), w =>
    (Q ≤ w ∧ w < 3 * Q ∧ B x' t ∧ w + β ≤ t + 2 * Q) ∨
    (w < Q ∧ t < 4 * Q ∧
      let τ := t % (2 * Q)
      w + β ≤ τ + Q ∧ τ < w + β ∧ (if τ < Q then B x' τ else F x'))

/-- **Elsholtz–Roth Theorem 3.5 (General-Dimension Block Induction Step):**
For EVERY `Q ≥ 1`, every Block `B` on `α × (ℤ / 4Q ℤ)`, every non-midpoint-reducible `F` on `α`,
and every `β ≤ Q`, the lifted set `BPlus Q B F β` is again a Block (and hence non-midpoint
reducible in one higher dimension)! -/
theorem elsholtz_roth_thm_3_5_block_induction {α : Type} {Q β : Nat}
    (hQ : 1 ≤ Q) (hβ : β ≤ Q)
    {add : α → α → α} {B : α → Nat → Prop} {F : α → Prop}
    (hB : IsBlock Q add B) (hF : NonMidpointReducible add F) :
    IsBlock Q (prodAdd Q add) (BPlus Q B F β) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Property (L): w < 3 Q
    intro ⟨x', t⟩ w h
    rcases h with ⟨_, hw, _, _⟩ | ⟨hw, _, _⟩ <;> omega
  · -- Property (B): No wrap-around triple wx + wz = 2 wy + 4 Q
    intro ⟨x', tx⟩ wx ⟨y', ty⟩ wy ⟨z', tz⟩ wz hx hy hz hwrap heq
    have hwx_lt : wx < 3 * Q := by rcases hx with ⟨_, h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    have hwz_lt : wz < 3 * Q := by rcases hz with ⟨_, h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    -- wx + wz = 2 wy + 4 Q with wx, wz < 3 Q forces wx > Q, wz > Q (high zone) and wy < Q (low zone)
    have hx_hi : B x' tx ∧ wx + β ≤ tx + 2 * Q := by
      rcases hx with ⟨_, _, h1, h2⟩ | ⟨h, _⟩
      · exact ⟨h1, h2⟩
      · omega
    have hz_hi : B z' tz ∧ wz + β ≤ tz + 2 * Q := by
      rcases hz with ⟨_, _, h1, h2⟩ | ⟨h, _⟩
      · exact ⟨h1, h2⟩
      · omega
    have hy_lo : ty < 4 * Q ∧ ty % (2 * Q) < wy + β ∧
        (if ty % (2 * Q) < Q then B y' (ty % (2 * Q)) else F y') := by
      rcases hy with ⟨h, _⟩ | ⟨_, h1, _, h2, h3⟩
      · omega
      · exact ⟨h1, h2, h3⟩
    have htx_lt : tx < 3 * Q := hB.level_lt x' tx hx_hi.1
    have htz_lt : tz < 3 * Q := hB.level_lt z' tz hz_hi.1
    let τy := ty % (2 * Q)
    have hadd_x : add x' z' = add y' y' := congrArg Prod.fst heq
    have hmod_t : (tx + tz) % (4 * Q) = (ty + ty) % (4 * Q) := congrArg Prod.snd heq
    have h2ty : (ty + ty) % (4 * Q) = (2 * τy) % (4 * Q) := double_mod_4Q hQ hy_lo.1
    rw [h2ty] at hmod_t
    -- Key inequality: tx + tz ≥ 2 wy + 2 β > 2 τy, and tx + tz < 6 Q
    -- So (tx + tz) ≡ 2 τy (mod 4 Q) forces tx + tz = 2 τy + 4 Q!
    have hwrap_t : tx + tz = 2 * τy + 4 * Q := by
      have hcases := mod_eq_imp_ge_cases (by omega : 0 < 4 * Q) (by omega) (by omega) hmod_t
      rcases hcases with h | h
      · omega
      · exact h
    have hτy_lt_Q : τy < Q := by omega
    have hBy : B y' τy := by
      have h3 : if τy < Q then B y' τy else F y' := hy_lo.2.2
      simp only [hτy_lt_Q, ite_true] at h3
      exact h3
    exact hB.no_wrap x' tx y' τy z' tz hx_hi.1 hBy hz_hi.1 hwrap_t hadd_x
  · -- Property (R): Every w-slice (w < 3 Q) is non-midpoint reducible in α × (ℤ / 4Q ℤ)
    intro w hw
    by_cases hwQ : Q ≤ w
    · -- High zone: w-slice is a subset of B, which is already reducible by Lemma 3.3!
      apply nonMidpointReducible_mono (S₂ := fun p => B p.1 p.2)
      · intro ⟨x', t⟩ hp
        rcases hp with ⟨_, _, hBxt, _⟩ | ⟨hw_lt, _⟩
        · exact hBxt
        · omega
      · exact elsholtz_roth_lemma_3_3_block_reducible hQ hB
    · -- Low zone (w < Q): pick maximum τ = t % (2 Q) in the nonempty finite list T!
      intro T hne hT
      have hT_lo : ∀ p, p ∈ T →
          p.2 < 4 * Q ∧ w + β ≤ p.2 % (2 * Q) + Q ∧ p.2 % (2 * Q) < w + β ∧
          (if p.2 % (2 * Q) < Q then B p.1 (p.2 % (2 * Q)) else F p.1) := by
        intro p hp
        rcases hT p hp with ⟨hwge, _⟩ | ⟨_, h1, h2, h3, h4⟩
        · omega
        · exact ⟨h1, h2, h3, h4⟩
      obtain ⟨τmax, ⟨p0, hp0, hp0τ⟩, hmax⟩ :=
        exists_max_in_list T hne (fun p => p.2 % (2 * Q))
      -- Pool BOTH doubled copies with p.2 % (2 * Q) = τmax into sliceList:
      -- any midpoint in T must satisfy px.2 % 2Q = pz.2 % 2Q = τmax AND px.2 = pz.2,
      -- forcing px.1 ≠ pz.1 inside the single reducible set P_{τmax}!
      let sliceList : List α := (T.filter (fun p => decide (p.2 % (2 * Q) = τmax))).map Prod.fst
      have hsl_ne : sliceList ≠ [] := by
        intro hemp
        have hmem0 : p0.1 ∈ sliceList :=
          List.mem_map.2 ⟨p0, List.mem_filter.2 ⟨hp0, decide_eq_true hp0τ⟩, rfl⟩
        rw [hemp] at hmem0
        cases hmem0
      have hP_red : NonMidpointReducible add (fun x => if τmax < Q then B x τmax else F x) := by
        by_cases hτQ : τmax < Q
        · simp only [hτQ, ite_true]
          exact hB.slices_red τmax (by omega)
        · simp only [hτQ, ite_false]
          exact hF
      have hsl_in : ∀ x, x ∈ sliceList → (if τmax < Q then B x τmax else F x) := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨p, hp, rfl⟩
        have hp' := List.mem_filter.1 hp
        have hpτ : p.2 % (2 * Q) = τmax := of_decide_eq_true hp'.2
        exact hpτ ▸ (hT_lo p hp'.1).2.2.2
      obtain ⟨y', hy'_sl, hy'_nmp⟩ := hP_red sliceList hsl_ne hsl_in
      rw [List.mem_map] at hy'_sl
      rcases hy'_sl with ⟨py, hpy_f, rfl⟩
      have hpy_T : py ∈ T := (List.mem_filter.1 hpy_f).1
      have hpy_τ : py.2 % (2 * Q) = τmax := of_decide_eq_true (List.mem_filter.1 hpy_f).2
      refine ⟨py, hpy_T, fun px hpx pz hpz hne_xz heq => ?_⟩
      have hadd_x : add px.1 pz.1 = add py.1 py.1 := congrArg Prod.fst heq
      have hmod_t : (px.2 + pz.2) % (4 * Q) = (py.2 + py.2) % (4 * Q) := congrArg Prod.snd heq
      have hx_info := hT_lo px hpx
      have hz_info := hT_lo pz hpz
      have hy_info := hT_lo py hpy_T
      have hτx_le : px.2 % (2 * Q) ≤ τmax := hmax px hpx
      have hτz_le : pz.2 % (2 * Q) ≤ τmax := hmax pz hpz
      have hmod_2Q : (px.2 % (2 * Q) + pz.2 % (2 * Q)) % (2 * Q) = (2 * τmax) % (2 * Q) := by
        have h1 := mod_4Q_to_mod_2Q hmod_t
        rw [Nat.add_mod px.2 pz.2, Nat.add_mod py.2 py.2, hpy_τ] at h1
        simpa [show τmax + τmax = 2 * τmax by omega] using h1
      have hτ_eq := mod_2Q_window_forces_eq hQ hτx_le hτz_le (by omega) (by omega) hmod_2Q
      have hτx_eq : px.2 % (2 * Q) = τmax := hτ_eq.1
      have hτz_eq : pz.2 % (2 * Q) = τmax := hτ_eq.2
      have hpx_eq_pz : px.2 = pz.2 := by
        have h1 := split_mod_half hQ hx_info.1
        have h2 := split_mod_half hQ hz_info.1
        rw [hτx_eq] at h1; rw [hτz_eq] at h2
        rw [double_mod_4Q hQ hy_info.1, hpy_τ] at hmod_t
        have hτmax_lt : τmax < 2 * Q := by
          rw [← hpy_τ]; exact Nat.mod_lt _ (by omega)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact h1.trans h2.symm
        · rw [h1, h2] at hmod_t
          have hge : 2 * τmax ≤ τmax + (τmax + 2 * Q) := by omega
          have hlt : τmax + (τmax + 2 * Q) < 2 * τmax + 2 * (4 * Q) := by omega
          rcases mod_eq_imp_ge_cases (by omega : 0 < 4 * Q) hge hlt hmod_t with he | he <;> omega
        · rw [h1, h2] at hmod_t
          have hge : 2 * τmax ≤ (τmax + 2 * Q) + τmax := by omega
          have hlt : (τmax + 2 * Q) + τmax < 2 * τmax + 2 * (4 * Q) := by omega
          rcases mod_eq_imp_ge_cases (by omega : 0 < 4 * Q) hge hlt hmod_t with he | he <;> omega
        · exact h1.trans h2.symm
      have hne1 : px.1 ≠ pz.1 := fun h1 => hne_xz (Prod.ext h1 hpx_eq_pz)
      have hpx_sl : px.1 ∈ sliceList :=
        List.mem_map.2 ⟨px, List.mem_filter.2 ⟨hpx, decide_eq_true hτx_eq⟩, rfl⟩
      have hpz_sl : pz.1 ∈ sliceList :=
        List.mem_map.2 ⟨pz, List.mem_filter.2 ⟨hpz, decide_eq_true hτz_eq⟩, rfl⟩
      exact hy'_nmp px.1 hpx_sl pz.1 hpz_sl hne1 hadd_x

/-! ## Part III: Lemma 4.2 (`E(γ)`), Proposition 4.5 (`T₃ = E(γ)⁺(F₁, β)`), & Exact Beat over EHPS/555tery -/

/-- Any subset of `ℤ / (4Q) ℤ` whose `mod 2Q` residues lie inside an interval of width `≤ Q`
is non-midpoint reducible! (Elsholtz–Roth Lemma 2.6 in discrete form.) -/
theorem mod2Q_window_reducible {Q a : Nat} (hQ : 1 ≤ Q) (ha : a + Q ≤ 2 * Q) :
    NonMidpointReducible (addMod Q) (fun u => u < 4 * Q ∧ a ≤ u % (2 * Q) ∧ u % (2 * Q) < a + Q) := by
  intro T hne hT
  obtain ⟨τmax, ⟨y, hy, hyτ⟩, hmax⟩ := exists_max_in_list T hne (fun u => u % (2 * Q))
  refine ⟨y, hy, fun x hx z hz hxz heq => ?_⟩
  have hx_i := hT x hx
  have hz_i := hT z hz
  have hy_i := hT y hy
  have hτx_le : x % (2 * Q) ≤ τmax := hmax x hx
  have hτz_le : z % (2 * Q) ≤ τmax := hmax z hz
  have hmod_2Q : (x % (2 * Q) + z % (2 * Q)) % (2 * Q) = (2 * τmax) % (2 * Q) := by
    have h1 := mod_4Q_to_mod_2Q heq
    rw [Nat.add_mod x z, Nat.add_mod y y, hyτ] at h1
    simpa [show τmax + τmax = 2 * τmax by omega] using h1
  have hτ_eq := mod_2Q_window_forces_eq hQ hτx_le hτz_le (by omega) (by omega) hmod_2Q
  have hτx_eq : x % (2 * Q) = τmax := hτ_eq.1
  have hτz_eq : z % (2 * Q) = τmax := hτ_eq.2
  have hx_cases := split_mod_half hQ hx_i.1
  have hz_cases := split_mod_half hQ hz_i.1
  rw [hτx_eq] at hx_cases; rw [hτz_eq] at hz_cases
  change (x + z) % (4 * Q) = (y + y) % (4 * Q) at heq
  rw [double_mod_4Q hQ hy_i.1, hyτ] at heq
  rcases hx_cases with h1 | h1 <;> rcases hz_cases with h2 | h2
  · exact hxz (h1.trans h2.symm)
  · rw [h1, h2] at heq
    rcases mod_eq_imp_ge_cases (by omega : 0 < 4 * Q) (by omega) (by omega) heq with he | he <;> omega
  · rw [h1, h2] at heq
    rcases mod_eq_imp_ge_cases (by omega : 0 < 4 * Q) (by omega) (by omega) heq with he | he <;> omega
  · exact hxz (h1.trans h2.symm)

/-- Interval `[a, b)` inside `[0, 2 Q)` is non-midpoint reducible in `ℤ / (4Q) ℤ`. -/
theorem half_interval_reducible {Q : Nat} (_hQ : 1 ≤ Q) :
    NonMidpointReducible (addMod Q) (fun u => u < 2 * Q) := by
  intro T hne hT
  obtain ⟨umax, ⟨y, hy, rfl⟩, hmax⟩ := exists_max_in_list T hne id
  refine ⟨y, hy, fun x hx z hz hxz heq => ?_⟩
  have hxl : x < 2 * Q := hT x hx
  have hzl : z < 2 * Q := hT z hz
  have hyl : y < 2 * Q := hT y hy
  have hxm : x ≤ y := hmax x hx
  have hzm : z ≤ y := hmax z hz
  change (x + z) % (4 * Q) = (y + y) % (4 * Q) at heq
  rw [Nat.mod_eq_of_lt (by omega : x + z < 4 * Q), Nat.mod_eq_of_lt (by omega : y + y < 4 * Q)] at heq
  omega

/-- The 1D reducible free-row set `F₁ = {u < 4 Q | u % (2 Q) < Q}` (Elsholtz–Roth Prop. 4.5). -/
def F1 (Q : Nat) (u : Nat) : Prop :=
  u < 4 * Q ∧ u % (2 * Q) < Q

theorem F1_reducible {Q : Nat} (hQ : 1 ≤ Q) : NonMidpointReducible (addMod Q) (F1 Q) := by
  apply nonMidpointReducible_mono (S₂ := fun u => u < 4 * Q ∧ 0 ≤ u % (2 * Q) ∧ u % (2 * Q) < 0 + Q)
  · intro u hu; exact ⟨hu.1, Nat.zero_le _, by simpa using hu.2⟩
  · exact mod2Q_window_reducible hQ (by omega)

/-- **Elsholtz–Roth Definition 4.1 (`E(γ)` at resolution `4 Q`):**
For `Q ≤ γ ≤ 2 Q`:
- Doubled part (`0 ≤ s < Q`): `u < 4 Q ∧ u % (2 Q) < min Q (s + 2 Q - γ)`
- Single part (`Q ≤ s < 3 Q`): `s ≤ u + γ ∧ u < 2 Q` (i.e. `max(0, s - γ) ≤ u < 2 Q`). -/
def EBlock (Q γ : Nat) (u s : Nat) : Prop :=
  (s < Q ∧ u < 4 * Q ∧ u % (2 * Q) < Q ∧ u % (2 * Q) + γ < s + 2 * Q) ∨
  (Q ≤ s ∧ s < 3 * Q ∧ s ≤ u + γ ∧ u < 2 * Q)

/-- **Elsholtz–Roth Lemma 4.2:** For every `Q ≥ 1` and `Q ≤ γ ≤ 2 Q`, `E(γ)` is a Block! -/
theorem elsholtz_roth_lemma_4_2_E_block {Q γ : Nat} (hQ : 1 ≤ Q) (_hγ_lo : Q ≤ γ) (_hγ_hi : γ ≤ 2 * Q) :
    IsBlock Q (addMod Q) (EBlock Q γ) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (L): s < 3 Q
    intro u s h
    rcases h with ⟨hs, _⟩ | ⟨_, hs, _⟩ <;> omega
  · -- (B): sx + sz = 2 sy + 4 Q implies (ux + uz) % (4 Q) ≠ (2 uy) % (4 Q)
    intro ux sx uy sy uz sz hx hy hz hwrap heq
    have hsx_lt : sx < 3 * Q := by rcases hx with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    have hsz_lt : sz < 3 * Q := by rcases hz with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    have hx_s : sx ≤ ux + γ ∧ ux < 2 * Q := by
      rcases hx with ⟨h, _⟩ | ⟨_, _, h1, h2⟩
      · omega
      · exact ⟨h1, h2⟩
    have hz_s : sz ≤ uz + γ ∧ uz < 2 * Q := by
      rcases hz with ⟨h, _⟩ | ⟨_, _, h1, h2⟩
      · omega
      · exact ⟨h1, h2⟩
    have hy_d : uy < 4 * Q ∧ uy % (2 * Q) + γ < sy + 2 * Q := by
      rcases hy with ⟨_, h1, _, h2⟩ | ⟨h, _⟩
      · exact ⟨h1, h2⟩
      · omega
    -- ux + uz ≥ sx + sz - 2 γ = 2 sy + 4 Q - 2 γ > 2 * (uy % 2Q)
    -- AND ux + uz < 4 Q AND 2 * (uy % 2Q) < 4 Q AND (2 * uy) % 4Q = (2 * (uy % 2Q)) % 4Q!
    change (ux + uz) % (4 * Q) = (uy + uy) % (4 * Q) at heq
    have h2uy : (uy + uy) % (4 * Q) = (2 * (uy % (2 * Q))) % (4 * Q) := double_mod_4Q hQ hy_d.1
    rw [h2uy] at heq
    have huy_lt : uy % (2 * Q) < 2 * Q := Nat.mod_lt uy (by omega)
    rw [Nat.mod_eq_of_lt (by omega : ux + uz < 4 * Q),
        Nat.mod_eq_of_lt (by omega : 2 * (uy % (2 * Q)) < 4 * Q)] at heq
    omega
  · -- (R): Every s-slice is non-midpoint reducible
    intro s hs
    by_cases hsQ : s < Q
    · apply nonMidpointReducible_mono (S₂ := F1 Q)
      · intro u hu
        rcases hu with ⟨_, h1, h2, _⟩ | ⟨hge, _⟩
        · exact ⟨h1, h2⟩
        · omega
      · exact F1_reducible hQ
    · apply nonMidpointReducible_mono (S₂ := fun u => u < 2 * Q)
      · intro u hu
        rcases hu with ⟨hlt, _⟩ | ⟨_, _, _, hu2⟩
        · omega
        · exact hu2
      · exact half_interval_reducible hQ

/-- **Elsholtz–Roth Proposition 4.5 (`T₃(β, γ) = E(γ)⁺(F₁, β)`):**
For every `Q ≥ 1`, `β ≤ Q`, and `Q ≤ γ ≤ 2 Q`, the 3D tower floor `T₃(β, γ)` is a 3D Block
and hence unconditionally non-midpoint reducible in `(ℤ / 4Q ℤ)³`! -/
def T3Block (Q β γ : Nat) : (Nat × Nat) → Nat → Prop :=
  BPlus Q (EBlock Q γ) (F1 Q) β

theorem elsholtz_roth_prop_4_5_T3_block {Q β γ : Nat}
    (hQ : 1 ≤ Q) (hβ : β ≤ Q) (hγ_lo : Q ≤ γ) (hγ_hi : γ ≤ 2 * Q) :
    IsBlock Q (prodAdd Q (addMod Q)) (T3Block Q β γ) :=
  elsholtz_roth_thm_3_5_block_induction hQ hβ
    (elsholtz_roth_lemma_4_2_E_block hQ hγ_lo hγ_hi) (F1_reducible hQ)

theorem elsholtz_roth_T3_reducible {Q β γ : Nat}
    (hQ : 1 ≤ Q) (hβ : β ≤ Q) (hγ_lo : Q ≤ γ) (hγ_hi : γ ≤ 2 * Q) :
    NonMidpointReducible (prodAdd Q (prodAdd Q (addMod Q))) (fun p => T3Block Q β γ p.1 p.2) :=
  elsholtz_roth_lemma_3_3_block_reducible hQ (elsholtz_roth_prop_4_5_T3_block hQ hβ hγ_lo hγ_hi)

/-! ## Part IV: Exact Kernel-Checked Cardinality of `T₃(1/8, 2/5)` on `(ℤ / 40 ℤ)³`
Beating BOTH EHPS (`7/24`) and 555tery (`73/250`)! -/

/-- Closed-form number of `u ∈ {0, …, 4Q - 1}` in the `s`-slice of `E(γ)`. -/
def eSliceCount (Q γ s : Nat) : Nat :=
  if s < Q then
    2 * min Q (s + 2 * Q - γ)
  else if s < 3 * Q then
    let lo := if s ≤ γ then 0 else s - γ
    if lo < 2 * Q then 2 * Q - lo else 0
  else 0

/-- Exact decidable membership predicate for `E(γ)` on `u, s < 4Q`. -/
def inEBool (Q γ u s : Nat) : Bool :=
  (s < Q && u < 4 * Q && u % (2 * Q) < Q && u % (2 * Q) + γ < s + 2 * Q) ||
  (Q ≤ s && s < 3 * Q && s ≤ u + γ && u < 2 * Q)

/-- Exact decidable membership predicate for `T₃(β, γ)` on `(u, s, w) ∈ [0, 4Q)³`. -/
def inT3Bool (Q β γ u s w : Nat) : Bool :=
  (Q ≤ w && w < 3 * Q && inEBool Q γ u s && w + β ≤ s + 2 * Q) ||
  (w < Q && s < 4 * Q &&
    let τ := s % (2 * Q)
    w + β ≤ τ + Q && τ < w + β && (if τ < Q then inEBool Q γ u τ else u < 4 * Q && u % (2 * Q) < Q))

theorem inEBool_iff (Q γ u s : Nat) : inEBool Q γ u s = true ↔ EBlock Q γ u s := by
  unfold inEBool EBlock
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h1, h2, h3, h4⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem inT3Bool_iff (Q β γ u s w : Nat) : inT3Bool Q β γ u s w = true ↔ T3Block Q β γ (u, s) w := by
  unfold inT3Bool T3Block BPlus F1
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, inEBool_iff]
  constructor
  · rintro (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩)
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · refine Or.inr ⟨h1, h2, h3, h4, ?_⟩
      by_cases hτ : s % (2 * Q) < Q
      · simp only [hτ, ite_true] at h5 ⊢
        exact (inEBool_iff Q γ u (s % (2 * Q))).1 h5
      · simp only [hτ, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h5 ⊢
        exact h5
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · refine Or.inr ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ?_⟩
      by_cases hτ : s % (2 * Q) < Q
      · simp only [hτ, ite_true] at h5 ⊢
        exact (inEBool_iff Q γ u (s % (2 * Q))).2 h5
      · simp only [hτ, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h5 ⊢
        exact h5

/-- Fast exact row count of `u < 4 Q` satisfying `inT3Bool Q β γ u s w` for fixed `(s, w)`. -/
def t3RowCount (Q β γ s w : Nat) : Nat :=
  if Q ≤ w && w < 3 * Q then
    if w + β ≤ s + 2 * Q then eSliceCount Q γ s else 0
  else if w < Q && s < 4 * Q then
    let τ := s % (2 * Q)
    if w + β ≤ τ + Q && τ < w + β then
      if τ < Q then eSliceCount Q γ τ else 2 * Q
    else 0
  else 0

def countRangeBool (n : Nat) (p : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countRangeBool k p + if p k then 1 else 0

def sumRangeNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRangeNat k f + f k

/-- Exact total cardinality of `T₃(β, γ)` on `{0, …, 4Q - 1}³` via closed-form `u`-slice counts. -/
def t3GridCard (Q β γ : Nat) : Nat :=
  sumRangeNat (4 * Q) (fun w => sumRangeNat (4 * Q) (fun s => t3RowCount Q β γ s w))

/-- Prove `eSliceCount 10 16 s` equals the exact brute count of `u < 40` in `E(16)` for every `s < 40`! -/
private theorem eSliceCount_10_16_exact :
    (List.range 40).all (fun s => decide (eSliceCount 10 16 s = countRangeBool 40 (fun u => inEBool 10 16 u s))) = true := by
  decide

private theorem f1Count_10_exact :
    countRangeBool 40 (fun u => decide (u < 40) && decide (u % 20 < 10)) = 20 := by
  decide

private theorem countRangeBool_false (n : Nat) : countRangeBool n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [countRangeBool, ih]

private theorem t3RowCount_10_5_16_exact (s w : Nat) (hs : s < 40) (hw : w < 40) :
    t3RowCount 10 5 16 s w = countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w) := by
  have he : ∀ s', s' < 40 → eSliceCount 10 16 s' = countRangeBool 40 (fun u => inEBool 10 16 u s') := by
    intro s' hs'
    exact of_decide_eq_true (List.all_eq_true.1 eSliceCount_10_16_exact s' (List.mem_range.2 hs'))
  have hcongr : ∀ p q : Nat → Bool, (∀ u, u < 40 → p u = q u) →
      countRangeBool 40 p = countRangeBool 40 q := by
    intro p q hpq
    suffices ∀ m, m ≤ 40 → countRangeBool m p = countRangeBool m q from this 40 (Nat.le_refl 40)
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [countRangeBool, ih (by omega), hpq k (by omega)]
  unfold t3RowCount
  by_cases hhi : 10 ≤ w ∧ w < 30
  · have hnotlo : ¬ w < 10 := by omega
    simp only [hhi.1, hhi.2, decide_true, Bool.and_self, ite_true]
    by_cases hcut : w + 5 ≤ s + 20
    · simp only [show w + 5 ≤ s + 2 * 10 from hcut, ite_true]
      rw [he s hs]
      apply hcongr
      intro u _
      simp [inT3Bool, hhi.1, hhi.2, hcut, hnotlo]
    · simp only [show ¬ (w + 5 ≤ s + 2 * 10) from hcut, ite_false]
      rw [hcongr _ (fun _ => false) (fun u _ => by simp [inT3Bool, hhi.1, hhi.2, hcut, hnotlo]),
          countRangeBool_false]
  · have hhi_f : (decide (10 ≤ w) && decide (w < 30)) = false := by
      by_cases h1 : 10 ≤ w
      · have h2 : ¬ w < 30 := fun h => hhi ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
    simp only [hhi_f, Bool.false_eq_true, ite_false]
    by_cases hlo : w < 10
    · have hnot10 : ¬ 10 ≤ w := by omega
      simp only [hlo, hs, decide_true, Bool.and_self, ite_true]
      by_cases hwin : w + 5 ≤ s % 20 + 10 ∧ s % 20 < w + 5
      · simp only [show w + 5 ≤ s % (2 * 10) + 10 from hwin.1,
                   show s % (2 * 10) < w + 5 from hwin.2, decide_true, Bool.and_self, ite_true]
        by_cases hτ : s % 20 < 10
        · simp only [show s % (2 * 10) < 10 from hτ, ite_true]
          rw [he (s % 20) (by omega)]
          apply hcongr
          intro u _
          simp [inT3Bool, hlo, hs, hwin.1, hwin.2, hτ, hnot10]
        · simp only [show ¬ (s % (2 * 10) < 10) from hτ, ite_false]
          rw [show 2 * 10 = 20 by rfl, ← f1Count_10_exact]
          apply hcongr
          intro u _
          simp [inT3Bool, hlo, hs, hwin.1, hwin.2, hτ, hnot10]
      · have hwin_f : (decide (w + 5 ≤ s % (2 * 10) + 10) && decide (s % (2 * 10) < w + 5)) = false := by
          by_cases h1 : w + 5 ≤ s % 20 + 10
          · have h2 : ¬ s % 20 < w + 5 := fun h => hwin ⟨h1, h⟩
            simp [show w + 5 ≤ s % (2 * 10) + 10 from h1, show ¬ s % (2 * 10) < w + 5 from h2]
          · simp [show ¬ w + 5 ≤ s % (2 * 10) + 10 from h1]
        simp only [hwin_f, Bool.false_eq_true, ite_false]
        rw [hcongr _ (fun _ => false) (fun u _ => by
          simp only [inT3Bool, hnot10, decide_false, Bool.false_and, Bool.false_or]
          by_cases h1 : w + 5 ≤ s % 20 + 10
          · have h2 : ¬ s % 20 < w + 5 := fun h => hwin ⟨h1, h⟩
            simp [hlo, hs, h1, h2]
          · simp [hlo, hs, h1]),
          countRangeBool_false]
    · have hw30 : ¬ w < 30 := by omega
      simp only [hlo, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
      rw [hcongr _ (fun _ => false) (fun u _ => by simp [inT3Bool, hlo, hw30]),
          countRangeBool_false]

/-- Exact total point count on `(ℤ / 40 ℤ)³`: `|T₃(1/8, 2/5) ∩ (ℤ / 40 ℤ)³| = 10,522`. -/
theorem t3GridCard_10_5_16_eq : t3GridCard 10 5 16 = 10522 := by
  decide

/-- Exact brute-sum equality: the full 3D point count of `T₃(1/8, 2/5)` over `[0, 40)³` equals `10,522`. -/
theorem t3_40_exact_cardinality :
    sumRangeNat 40 (fun w => sumRangeNat 40 (fun s => countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w))) = 10522 := by
  have hsum_congr : ∀ (n : Nat) (f g : Nat → Nat), (∀ i, i < n → f i = g i) →
      sumRangeNat n f = sumRangeNat n g := by
    intro n f g hfg
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumRangeNat, ih (fun i hi => hfg i (by omega)), hfg k (by omega)]
  rw [← t3GridCard_10_5_16_eq]
  unfold t3GridCard
  apply hsum_congr 40
  intro w hw
  apply hsum_congr 40
  intro s hs
  exact (t3RowCount_10_5_16_exact s w hs hw).symm

/-- **Elsholtz–Roth (2026) Concrete Beat over BOTH EHPS (2024) and 555tery (2026):**
The explicit non-midpoint-reducible 3D block `T₃(1/8, 2/5)` on `(ℤ / 40 ℤ)³` has exact density
`10,522 / 64,000`, whose per-dimension density strictly exceeds BOTH:
- EHPS (2024) `√(7/24)`: `(10522 / 64000)² > (7 / 24)³`, AND
- 555tery (2026) `√(73/250)`: `(10522 / 64000)² > (73 / 250)³`! -/
theorem elsholtz_roth_T3_beats_EHPS_and_555tery :
    NonMidpointReducible (prodAdd 10 (prodAdd 10 (addMod 10))) (fun p => T3Block 10 5 16 p.1 p.2) ∧
    sumRangeNat 40 (fun w => sumRangeNat 40 (fun s => countRangeBool 40 (fun u => inT3Bool 10 5 16 u s w))) = 10522 ∧
    10522 ^ 2 * 24 ^ 3 > 7 ^ 3 * 64000 ^ 2 ∧
    10522 ^ 2 * 250 ^ 3 > 73 ^ 3 * 64000 ^ 2 :=
  ⟨elsholtz_roth_T3_reducible (by decide) (by decide) (by decide) (by decide),
   t3_40_exact_cardinality,
   by decide,
   by decide⟩

end TenFrontiers.ElsholtzRoth
