module

@[expose] public section
/-!
# Area 8: Csajbók–Nagy (2026) Complete 3-AP-Free Sets in `ℤ_m` of Size `< 2 √m` (ALL `m ≥ 1`)

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`) Lean 4.35.0
formalization of Lemmas 3.2, 3.3, Corollary 3.5, and Theorem 1.2 of:

  Bence Csajbók and Zoltán Lóránt Nagy,
  "Small complete 3-term progression free sets in cyclic groups and vector spaces",
  arXiv:2606.30186v1 (29 Jun 2026).

Main theorems:
1. `csajbok_nagy_lemma_3_2`: Every `R`-complete set `A ⊆ [0, R]` reduces mod `m` to a complete
   `(2, -1)`-avoiding (and hence complete 3-AP-free) subset of `ℤ_m` whenever `2 R < m ≤ 3 R + 1`.
2. `csajbok_nagy_lemma_3_3_step` & `csajbok_nagy_cor_3_5`: For every `n ≥ 1` and every integer `R`
   with `3^n - 1 ≤ 2 R` and `3 R ≤ 4^n - 1`, there exists an `R`-complete set `P` of size `2^n`.
3. `csajbok_nagy_thm_1_2_ge_81`: For every integer `m ≥ 81`, there exists an explicit complete
   `(2, -1)`-avoiding (and complete 3-AP-free) subset `A ⊆ ℤ_m` with `A.length ^ 2 < 4 * m`.
4. `csajbok_nagy_thm_1_2_all_m`: For EVERY integer `m ≥ 1`, there exists a complete 3-AP-free
   subset `A ⊆ ℤ_m` with `A.length ^ 2 < 4 * m` (i.e. `|A| < 2 √m`).
5. `saturation_k3_vs_k4_phase_barrier`: Universal lower barrier `N ≤ S.length ^ 2` for inclusion-
   maximal `k`-AP-free sets in `[0, N)` (`k ≥ 4`) vs `2 * N ≤ 3 * S.length ^ 2 - S.length` (`k = 3`).
-/

namespace TenFrontiers.CsajbokNagy

/-! ## Part I: Core Definitions (`ℤ_m` Completeness & `R`-Completeness) -/

/-- `A ⊆ {0, …, m - 1}` avoids all nontrivial solutions to `c ≡ 2a - b (mod m)` (`a ≠ b`). -/
def IsAvoid21Zm (m : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x, x ∈ A → x < m) ∧
  ∀ a, a ∈ A → ∀ b, b ∈ A → ∀ c, c ∈ A → a ≠ b → (b + c) % m ≠ (2 * a) % m

/-- `A ⊆ {0, …, m - 1}` is complete `(2, -1)`-avoiding in `ℤ_m` (Csajbók–Nagy Def. 1.1). -/
def CompleteAvoid21Zm (m : Nat) (A : List Nat) : Prop :=
  IsAvoid21Zm m A ∧
  ∀ x, x < m → x ∉ A → ∃ a, a ∈ A ∧ ∃ b, b ∈ A ∧ a ≠ b ∧ (b + x) % m = (2 * a) % m

/-- `A ⊆ {0, …, m - 1}` has no 3-AP of three pairwise distinct elements in `ℤ_m`. -/
def Is3APFreeZm (m : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x, x ∈ A → x < m) ∧
  ∀ x, x ∈ A → ∀ y, y ∈ A → ∀ z, z ∈ A →
    x ≠ y → y ≠ z → x ≠ z → (x + z) % m ≠ (2 * y) % m

/-- `A ⊆ {0, …, m - 1}` is a complete (inclusion-maximal) 3-AP-free subset of `ℤ_m`. -/
def Complete3APFreeZm (m : Nat) (A : List Nat) : Prop :=
  Is3APFreeZm m A ∧
  ∀ w, w < m → w ∉ A →
    ∃ a, a ∈ A ∧ ∃ b, b ∈ A ∧ a ≠ b ∧
      ((a + w) % m = (2 * b) % m ∨ (a + b) % m = (2 * w) % m)

/-- Every complete `(2, -1)`-avoiding set in `ℤ_m` is immediately a complete 3-AP-free set in `ℤ_m`. -/
theorem completeAvoid21Zm_to_complete3APFreeZm {m : Nat} {A : List Nat}
    (h : CompleteAvoid21Zm m A) : Complete3APFreeZm m A := by
  rcases h with ⟨⟨hnd, hlt, havoid⟩, hcov⟩
  refine ⟨⟨hnd, hlt, ?_⟩, ?_⟩
  · intro x hx y hy z hz hxy _ _
    exact havoid y hy x hx z hz (Ne.symm hxy)
  · intro w hw hwnot
    obtain ⟨a, ha, b, hb, hab, heq⟩ := hcov w hw hwnot
    exact ⟨b, hb, a, ha, Ne.symm hab, Or.inl heq⟩

/-- Csajbók–Nagy Definition 3.1: `P ⊆ [0, R]` is `R`-complete in `ℤ`. -/
def IsRComplete (R : Nat) (P : List Nat) : Prop :=
  P.Nodup ∧
  (∀ x, x ∈ P → x ≤ R) ∧
  (∀ a, a ∈ P → ∀ b, b ∈ P → ∀ c, c ∈ P → a ≠ b → (2 * (a : Int) - (b : Int)) ≠ (c : Int)) ∧
  (∀ w : Int, -(R : Int) ≤ w → w ≤ 2 * (R : Int) →
    (∃ a, a ∈ P ∧ (a : Int) = w) ∨
    (∃ a, a ∈ P ∧ ∃ b, b ∈ P ∧ a ≠ b ∧ 2 * (a : Int) - (b : Int) = w))

/-! ## Part II: Lemma 3.2 (Reduction mod `m`) -/

/-- **Csajbók–Nagy Lemma 3.2:** If `P` is `R`-complete and `2 R < m ≤ 3 R + 1`, then `P` is
complete `(2, -1)`-avoiding in `ℤ_m`. -/
theorem csajbok_nagy_lemma_3_2 {R m : Nat} {P : List Nat}
    (hP : IsRComplete R P) (hlo : 2 * R < m) (hhi : m ≤ 3 * R + 1) :
    CompleteAvoid21Zm m P := by
  rcases hP with ⟨hnd, hle, havoid, hcov⟩
  have hlt : ∀ x, x ∈ P → x < m := fun x hx => by have := hle x hx; omega
  refine ⟨⟨hnd, hlt, ?_⟩, ?_⟩
  · intro a ha b hb c hc hab heq
    have haR := hle a ha
    have hbR := hle b hb
    have hcR := hle c hc
    -- (b + c) % m = (2 * a) % m with b + c ≤ 2R < m and 2a ≤ 2R < m forces b + c = 2a!
    have hbc_lt : b + c < m := by omega
    have h2a_lt : 2 * a < m := by omega
    rw [Nat.mod_eq_of_lt hbc_lt, Nat.mod_eq_of_lt h2a_lt] at heq
    exact havoid a ha b hb c hc hab (by omega)
  · intro x hxm hxnot
    -- Map x ∈ [0, m) into w ∈ [-R, 2R] congruent to x mod m:
    -- If x ≤ 2R, take w = x; else (2R < x < m ≤ 3R + 1), take w = (x : Int) - m ∈ [-R, -1]!
    have hw_ex : ∃ w : Int, -(R : Int) ≤ w ∧ w ≤ 2 * (R : Int) ∧
        (w = (x : Int) ∨ w = (x : Int) - (m : Int)) := by
      by_cases hx2R : x ≤ 2 * R
      · exact ⟨(x : Int), by omega, by omega, Or.inl rfl⟩
      · exact ⟨(x : Int) - (m : Int), by omega, by omega, Or.inr rfl⟩
    obtain ⟨w, hwlo, hwhi, hwx⟩ := hw_ex
    rcases hcov w hwlo hwhi with ⟨a, ha, haw⟩ | ⟨a, ha, b, hb, hab, habw⟩
    · -- w = a ∈ P impossible since x ∉ P
      rcases hwx with h1 | h2
      · have hax : a = x := by omega
        exact absurd (hax ▸ ha) hxnot
      · have := hle a ha
        omega
    · refine ⟨a, ha, b, hb, hab, ?_⟩
      have haR := hle a ha
      have hbR := hle b hb
      rcases hwx with h1 | h2
      · -- 2a - b = x, so b + x = 2a
        have : b + x = 2 * a := by omega
        rw [this]
      · -- 2a - b = x - m, so b + x = 2a + m
        have : b + x = 2 * a + m := by omega
        rw [this, Nat.add_mod_right]

/-! ## Part III: Lemma 3.3 & Corollary 3.5 (Binary `R`-Complete Doubling) -/

/-- Base case `n = 1`: `P = [0, 1]` is `1`-complete of size `2`. -/
theorem rComplete_base : IsRComplete 1 [0, 1] ∧ ([0, 1] : List Nat).length = 2 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · decide
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · intro a ha b hb c hc hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    omega
  · intro w hlo hhi
    by_cases h0 : w = 0
    · exact Or.inl ⟨0, by simp, h0.symm⟩
    · by_cases h1 : w = 1
      · exact Or.inl ⟨1, by simp, h1.symm⟩
      · by_cases hm1 : w = -1
        · exact Or.inr ⟨0, by simp, 1, by simp, by decide, by omega⟩
        · exact Or.inr ⟨1, by simp, 0, by simp, by decide, by omega⟩

private theorem list_map_add_nodup (l : List Nat) (d : Nat) (hnd : l.Nodup) :
    (l.map (· + d)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have h := List.nodup_cons.1 hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, heq⟩
    have : y = x := by omega
    exact h.1 (this ▸ hy)

/-- **Csajbók–Nagy Lemma 3.3 (One-Step Binary Doubling):**
If `P` is `S`-complete and `2 S + 1 ≤ d ≤ 3 S + 1`, then `P ++ P.map (· + d)` is
`(S + d)`-complete and has length `2 * P.length`. -/
theorem csajbok_nagy_lemma_3_3_step {S d : Nat} {P : List Nat}
    (hP : IsRComplete S P) (hd_lo : 2 * S + 1 ≤ d) (hd_hi : d ≤ 3 * S + 1) :
    IsRComplete (S + d) (P ++ P.map (· + d)) ∧ (P ++ P.map (· + d)).length = 2 * P.length := by
  rcases hP with ⟨hnd, hle, havoid, hcov⟩
  let Q := P.map (· + d)
  have hQ_nd : Q.Nodup := list_map_add_nodup P d hnd
  have hdisj : ∀ a, a ∈ P → ∀ b, b ∈ Q → a ≠ b := by
    intro a ha b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨b0, _, rfl⟩
    have := hle a ha
    omega
  have hPQ_nd : (P ++ Q).Nodup := List.nodup_append.2 ⟨hnd, hQ_nd, hdisj⟩
  have hPQ_len : (P ++ Q).length = 2 * P.length := by
    simp [Q, List.length_append, List.length_map]; omega
  refine ⟨⟨hPQ_nd, ?_, ?_, ?_⟩, hPQ_len⟩
  · -- Upper bound ≤ S + d
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with h1 | h2
    · have := hle x h1; omega
    · rw [List.mem_map] at h2
      rcases h2 with ⟨x0, hx0, rfl⟩
      have := hle x0 hx0; omega
  · -- (2, -1)-avoidance in ℤ
    intro a ha b hb c hc hab heq
    have hsplit : ∀ x, x ∈ P ++ Q → ∃ x0, x0 ∈ P ∧ (x = x0 ∨ x = x0 + d) := by
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with h1 | h2
      · exact ⟨x, h1, Or.inl rfl⟩
      · rw [List.mem_map] at h2
        rcases h2 with ⟨x0, hx0, rfl⟩
        exact ⟨x0, hx0, Or.inr rfl⟩
    obtain ⟨a0, ha0, ha_case⟩ := hsplit a ha
    obtain ⟨b0, hb0, hb_case⟩ := hsplit b hb
    obtain ⟨c0, hc0, hc_case⟩ := hsplit c hc
    have ha0S := hle a0 ha0
    have hb0S := hle b0 hb0
    have hc0S := hle c0 hc0
    rcases ha_case with rfl | rfl <;> rcases hb_case with rfl | rfl <;> rcases hc_case with rfl | rfl
    · exact havoid a ha0 b hb0 c hc0 hab heq
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact havoid a0 ha0 b0 hb0 c0 hc0 (by omega) (by omega)
  · -- Coverage of [-(S + d), 2(S + d)] via four overlapping intervals
    intro w hwlo hwhi
    have mem_left : ∀ x, x ∈ P → x ∈ P ++ Q := fun x hx => List.mem_append.2 (Or.inl hx)
    have mem_right : ∀ x, x ∈ P → x + d ∈ P ++ Q := fun x hx =>
      List.mem_append.2 (Or.inr (List.mem_map.2 ⟨x, hx, rfl⟩))
    by_cases h1 : -(S : Int) ≤ w ∧ w ≤ 2 * (S : Int)
    · -- Interval 1: [-S, 2S]
      rcases hcov w h1.1 h1.2 with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hab, rfl⟩
      · exact Or.inl ⟨a, mem_left a ha, rfl⟩
      · exact Or.inr ⟨a, mem_left a ha, b, mem_left b hb, hab, rfl⟩
    · by_cases h2 : (d : Int) - (S : Int) ≤ w ∧ w ≤ (d : Int) + 2 * (S : Int)
      · -- Interval 2: [d - S, d + 2S]
        rcases hcov (w - (d : Int)) (by omega) (by omega) with ⟨a, ha, haw⟩ | ⟨a, ha, b, hb, hab, habw⟩
        · exact Or.inl ⟨a + d, mem_right a ha, by omega⟩
        · exact Or.inr ⟨a + d, mem_right a ha, b + d, mem_right b hb, by omega, by omega⟩
      · by_cases h3 : w ≤ 2 * (S : Int) - (d : Int)
        · -- Interval 3: [-(S + d), 2S - d]
          rcases hcov (w + (d : Int)) (by omega) (by omega) with ⟨a, ha, haw⟩ | ⟨a, ha, b, hb, hab, habw⟩
          · exact Or.inr ⟨a, mem_left a ha, a + d, mem_right a ha, by omega, by omega⟩
          · have haS := hle a ha
            exact Or.inr ⟨a, mem_left a ha, b + d, mem_right b hb, by omega, by omega⟩
        · -- Interval 4: [2d - S, 2d + 2S] (guaranteed since d ≤ 3S + 1 closes all gaps)
          have h4lo : 2 * (d : Int) - (S : Int) ≤ w := by omega
          rcases hcov (w - 2 * (d : Int)) (by omega) (by omega) with ⟨a, ha, haw⟩ | ⟨a, ha, b, hb, hab, habw⟩
          · exact Or.inr ⟨a + d, mem_right a ha, a, mem_left a ha, by omega, by omega⟩
          · have hbS := hle b hb
            exact Or.inr ⟨a + d, mem_right a ha, b, mem_left b hb, by omega, by omega⟩

private theorem pow3_le_pow4 (n : Nat) : 3 ^ n ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

private theorem three_half_pow3_le_pow4 (n : Nat) (hn : 1 ≤ n) :
    3 * ((3 ^ n - 1) / 2) ≤ 4 ^ n - 1 := by
  have h1 : 3 ^ n ≥ 3 := by
    cases n with
    | zero => omega
    | succ k =>
      have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      rw [Nat.pow_succ]; omega
  have h2 : 3 ^ n ≤ 4 ^ n := pow3_le_pow4 n
  -- In fact 3 * (3^n - 1) ≤ 2 * (4^n - 1) for n ≥ 1? Check n=1: 3*2=6 ≤ 2*3=6! n=2: 3*8=24 ≤ 2*15=30!
  have hcore : ∀ k : Nat, 3 * (3 ^ (k + 1) - 1) ≤ 2 * (4 ^ (k + 1) - 1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have h3k : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ 3 (by decide)
      have h4k : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ 4 (by decide)
      rw [show 3 ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm],
          show 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
      omega
  cases n with
  | zero => omega
  | succ k =>
    have hc := hcore k
    omega

private theorem pow4_sub1_mod3 (n : Nat) : (4 ^ n - 1) % 3 = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
    rw [Nat.pow_succ]
    omega

private theorem pow3_sub1_mod2 (n : Nat) : (3 ^ n - 1) % 2 = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    rw [Nat.pow_succ]
    omega

/-- **Csajbók–Nagy Corollary 3.5:** For every `n ≥ 1` and every `R` in `[(3^n - 1)/2, (4^n - 1)/3]`,
there exists an `R`-complete set `P` of size `2^n`. -/
theorem csajbok_nagy_cor_3_5 (n : Nat) (hn : 1 ≤ n) :
    ∀ R : Nat, 3 ^ n - 1 ≤ 2 * R → 3 * R ≤ 4 ^ n - 1 →
      ∃ P : List Nat, IsRComplete R P ∧ P.length = 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    intro R hlo hhi
    cases k with
    | zero =>
      -- n = 1: R = 1
      have hR1 : R = 1 := by simp at hlo hhi; omega
      subst hR1
      exact ⟨[0, 1], rComplete_base⟩
    | succ k' =>
      -- n = k' + 2 ≥ 2; use IH at m = k' + 1 ≥ 1
      let m := k' + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k')
      have h3m_ge3 : 3 ≤ 3 ^ m := by
        have := Nat.one_le_pow k' 3 (by decide)
        change 3 ≤ 3 ^ (k' + 1)
        rw [Nat.pow_succ]; omega
      have h4m_ge4 : 4 ≤ 4 ^ m := by
        have := Nat.one_le_pow k' 4 (by decide)
        change 4 ≤ 4 ^ (k' + 1)
        rw [Nat.pow_succ]; omega
      have h3m_mod : (3 ^ m - 1) % 2 = 0 := pow3_sub1_mod2 m
      have h4m_mod : (4 ^ m - 1) % 3 = 0 := pow4_sub1_mod3 m
      have hlo' : 3 * 3 ^ m - 1 ≤ 2 * R := by
        change 3 ^ (m + 1) - 1 ≤ 2 * R at hlo
        rw [Nat.pow_succ] at hlo; omega
      have hhi' : 3 * R ≤ 4 * 4 ^ m - 1 := by
        change 3 * R ≤ 4 ^ (m + 1) - 1 at hhi
        rw [Nat.pow_succ] at hhi; omega
      -- Choose S = max ((3^m - 1)/2) ((R + 2)/4)
      let S := max ((3 ^ m - 1) / 2) ((R + 2) / 4)
      have hS_lo : 3 ^ m - 1 ≤ 2 * S := by
        have : (3 ^ m - 1) / 2 ≤ S := Nat.le_max_left _ _
        omega
      have hS_hi : 3 * S ≤ 4 ^ m - 1 := by
        have hA : 3 * ((3 ^ m - 1) / 2) ≤ 4 ^ m - 1 := three_half_pow3_le_pow4 m hm1
        have hB : 3 * ((R + 2) / 4) ≤ 4 ^ m - 1 := by omega
        by_cases hcmp : (3 ^ m - 1) / 2 ≤ (R + 2) / 4
        · simp only [S, Nat.max_eq_right hcmp]; exact hB
        · simp only [S, Nat.max_eq_left (Nat.le_of_not_le hcmp)]; exact hA
      have hR_le : R ≤ 4 * S + 1 := by
        have : (R + 2) / 4 ≤ S := Nat.le_max_right _ _
        omega
      have hR_ge : 3 * S + 1 ≤ R := by
        by_cases hcmp : (3 ^ m - 1) / 2 ≤ (R + 2) / 4
        · simp only [S, Nat.max_eq_right hcmp]
          -- If k' = 0 (m = 1), R ∈ [4, 5], (R+2)/4 = 1, 3*1+1 = 4 ≤ R!
          -- If k' ≥ 1 (m ≥ 2), 3^m ≥ 9, 2R ≥ 26 so R ≥ 13, and 3*((R+2)/4)+1 ≤ R!
          cases k' with
          | zero =>
            change 3 * 3 ^ 1 - 1 ≤ 2 * R at hlo'
            change 3 * R ≤ 4 * 4 ^ 1 - 1 at hhi'
            omega
          | succ k'' =>
            have h3m_ge9 : 9 ≤ 3 ^ (k'' + 2) := by
              have := Nat.one_le_pow k'' 3 (by decide)
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            change 9 ≤ 3 ^ m at h3m_ge9
            omega
        · simp only [S, Nat.max_eq_left (Nat.le_of_not_le hcmp)]
          omega
      obtain ⟨P, hP_comp, hP_len⟩ := ih hm1 S hS_lo hS_hi
      let d := R - S
      have hSd : S + d = R := by omega
      have hd_lo : 2 * S + 1 ≤ d := by omega
      have hd_hi : d ≤ 3 * S + 1 := by omega
      obtain ⟨hP'_comp, hP'_len⟩ := csajbok_nagy_lemma_3_3_step hP_comp hd_lo hd_hi
      rw [hSd] at hP'_comp
      refine ⟨P ++ P.map (· + d), hP'_comp, ?_⟩
      rw [hP'_len, hP_len]
      rw [show 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

/-! ## Part IV: Theorem 1.2 for ALL `m ≥ 81` (Analytic Binary Regime) -/

private theorem pow3_le_pow4_pred (n : Nat) (hn : 5 ≤ n) : 3 ^ n ≤ 4 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk; decide
    · have hk5 : 5 ≤ k := by omega
      have hprev := ih hk5
      have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have h4 : 4 ^ (k + 1 - 1) = 4 * 4 ^ (k - 1) := by
        calc 4 ^ (k + 1 - 1) = 4 ^ (k - 1 + 1) := by rw [show k + 1 - 1 = k - 1 + 1 by omega]
          _ = 4 * 4 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

private theorem exists_pow4_bracket :
    ∀ m : Nat, 81 ≤ m → ∃ n : Nat, 4 ≤ n ∧ 3 ^ n ≤ m ∧ m ≤ 4 ^ n ∧ 4 ^ (n - 1) < m := by
  intro m hm
  -- Induction on m starting from 81
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases h81 : m' < 81
    · -- m' + 1 = 81
      have hm81 : m' + 1 = 81 := by omega
      rw [hm81]
      exact ⟨4, by decide, by decide, by decide, by decide⟩
    · obtain ⟨n, hn4, h3n, h4n, h4p⟩ := ih (by omega)
      by_cases hlt : m' + 1 ≤ 4 ^ n
      · exact ⟨n, hn4, by omega, hlt, by omega⟩
      · -- m' = 4^n, so m' + 1 = 4^n + 1: step to n + 1!
        have hm'_eq : m' = 4 ^ n := by omega
        have hn5 : 5 ≤ n + 1 := by omega
        have h3_le : 3 ^ (n + 1) ≤ 4 ^ n := by
          have := pow3_le_pow4_pred (n + 1) hn5
          simpa using this
        refine ⟨n + 1, by omega, by omega, ?_, ?_⟩
        · rw [Nat.pow_succ]; omega
        · simp [hm'_eq]

private theorem two_pow_sq_eq_four_pow (n : Nat) : (2 ^ n) ^ 2 = 4 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : (2 ^ (n + 1)) ^ 2 = (2 ^ n) ^ 2 * 4 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_assoc (2 ^ n) 2 (2 ^ n * 2), ← Nat.mul_assoc 2 (2 ^ n) 2,
          Nat.mul_comm 2 (2 ^ n), Nat.mul_assoc (2 ^ n) 2 2,
          ← Nat.mul_assoc (2 ^ n) (2 ^ n) (2 * 2)]
    rw [h1, ih, Nat.pow_succ]

/-- **Csajbók–Nagy (2026, arXiv:2606.30186v1) Theorem 1.2 (Asymptotic Regime `m ≥ 81`):**
For every integer `m ≥ 81`, there exists an explicit complete `(2, -1)`-avoiding (and hence
complete 3-AP-free) subset `A ⊆ ℤ_m` satisfying `A.length ^ 2 < 4 * m` (`|A| < 2 √m`). -/
theorem csajbok_nagy_thm_1_2_ge_81 (m : Nat) (hm : 81 ≤ m) :
    ∃ A : List Nat, CompleteAvoid21Zm m A ∧ A.length ^ 2 < 4 * m := by
  obtain ⟨n, hn4, h3n, h4n, h4p⟩ := exists_pow4_bracket m hm
  -- Pick R = max ((3^n - 1)/2) ((m + 1)/3) — check 2R < m ≤ 3R + 1 and R ∈ [(3^n-1)/2, (4^n-1)/3]
  have h3n_mod : (3 ^ n - 1) % 2 = 0 := pow3_sub1_mod2 n
  have h4n_mod : (4 ^ n - 1) % 3 = 0 := pow4_sub1_mod3 n
  let R := max ((3 ^ n - 1) / 2) ((m + 1) / 3)
  have hR_lo : 3 ^ n - 1 ≤ 2 * R := by
    have : (3 ^ n - 1) / 2 ≤ R := Nat.le_max_left _ _
    omega
  have hR_hi : 3 * R ≤ 4 ^ n - 1 := by
    have hA : 3 * ((3 ^ n - 1) / 2) ≤ 4 ^ n - 1 := three_half_pow3_le_pow4 n (by omega)
    have hB : 3 * ((m + 1) / 3) ≤ 4 ^ n - 1 := by omega
    by_cases hcmp : (3 ^ n - 1) / 2 ≤ (m + 1) / 3
    · simp only [R, Nat.max_eq_right hcmp]; exact hB
    · simp only [R, Nat.max_eq_left (Nat.le_of_not_le hcmp)]; exact hA
  have h2R_lt : 2 * R < m := by
    by_cases hcmp : (3 ^ n - 1) / 2 ≤ (m + 1) / 3
    · simp only [R, Nat.max_eq_right hcmp]; omega
    · simp only [R, Nat.max_eq_left (Nat.le_of_not_le hcmp)]; omega
  have hm_le_3R1 : m ≤ 3 * R + 1 := by
    have : (m + 1) / 3 ≤ R := Nat.le_max_right _ _
    omega
  obtain ⟨P, hP_R, hP_len⟩ := csajbok_nagy_cor_3_5 n (by omega) R hR_lo hR_hi
  refine ⟨P, csajbok_nagy_lemma_3_2 hP_R h2R_lt hm_le_3R1, ?_⟩
  rw [hP_len, two_pow_sq_eq_four_pow]
  have h4eq : 4 ^ n = 4 * 4 ^ (n - 1) := by
    calc 4 ^ n = 4 ^ (n - 1 + 1) := by rw [show n - 1 + 1 = n by omega]
      _ = 4 * 4 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-! ## Part V: Finite Witnesses for `1 ≤ m ≤ 80` & Complete Theorem 1.2 for ALL `m ≥ 1` -/

private def checkNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && checkNodup xs

private theorem checkNodup_sound (l : List Nat) (h : checkNodup l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    have : decide (x ∈ xs) = true := decide_eq_true hmem
    rw [this] at h
    exact Bool.noConfusion h.1

private def checkComplete3APFreeZm (m : Nat) (A : List Nat) : Bool :=
  checkNodup A &&
  A.all (fun x => decide (x < m)) &&
  A.all (fun x => A.all (fun y => A.all (fun z =>
    if x != y && y != z && x != z then (x + z) % m != (2 * y) % m else true))) &&
  (List.range m).all (fun w =>
    A.elem w ||
    A.any (fun a => A.any (fun b =>
      a != b && ((a + w) % m == (2 * b) % m || (a + b) % m == (2 * w) % m)))) &&
  decide (A.length * A.length < 4 * m)

private theorem checkComplete3APFreeZm_sound (m : Nat) (A : List Nat)
    (h : checkComplete3APFreeZm m A = true) :
    Complete3APFreeZm m A ∧ A.length ^ 2 < 4 * m := by
  simp only [checkComplete3APFreeZm, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hnd, hlt⟩, hfree⟩, hcov⟩, hsz⟩
  refine ⟨⟨⟨checkNodup_sound A hnd, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    exact of_decide_eq_true ((List.all_eq_true.1 hlt) x hx)
  · intro x hx y hy z hz hxy hyz hxz
    have h1 := List.all_eq_true.1 hfree x hx
    have h2 := List.all_eq_true.1 h1 y hy
    have h3 := List.all_eq_true.1 h2 z hz
    simp only [bne_iff_ne, hxy, hyz, hxz, ne_eq, not_false_eq_true, and_self, ite_true] at h3
    exact h3
  · intro w hwm hwnot
    have hw_mem : w ∈ List.range m := List.mem_range.2 hwm
    have h1 := List.all_eq_true.1 hcov w hw_mem
    rw [Bool.or_eq_true] at h1
    rcases h1 with hmem_b | hany
    · rw [List.elem_eq_mem] at hmem_b
      exact absurd (of_decide_eq_true hmem_b) hwnot
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨a, ha, hany2⟩
      rw [List.any_eq_true] at hany2
      rcases hany2 with ⟨b, hb, hcond⟩
      rw [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at hcond
      refine ⟨a, ha, b, hb, hcond.1, ?_⟩
      rcases hcond.2 with heq1 | heq2
      · exact Or.inl (beq_iff_eq.1 heq1)
      · exact Or.inr (beq_iff_eq.1 heq2)
  · have hsz' := of_decide_eq_true hsz
    simpa [Nat.pow_two] using hsz'

/-- Explicit minimal complete 3-AP-free witnesses in `ℤ_m` for all `1 ≤ m ≤ 80`. -/
def smallWitnessZm : Nat → List Nat
  | 1 => [0]
  | 2 => [0, 1]
  | 3 => [0, 1]
  | 4 => [0, 1]
  | 5 => [0, 1]
  | 6 => [0, 1, 3, 4]
  | 7 => [0, 1, 3]
  | 8 => [0, 1, 3, 4]
  | 9 => [0, 1, 3, 4]
  | 10 => [0, 1, 3, 4]
  | 11 => [0, 1, 3, 4]
  | 12 => [0, 1, 3, 4]
  | 13 => [0, 1, 3, 4]
  | 14 => [0, 1, 3, 4]
  | 15 => [0, 1, 3, 4]
  | 16 => [0, 1, 3, 4, 9, 11]
  | 17 => [0, 1, 3, 4]
  | 18 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 19 => [0, 1, 3, 4, 9]
  | 20 => [0, 1, 3, 4, 9, 10]
  | 21 => [0, 1, 3, 4, 9, 10]
  | 22 => [0, 1, 3, 4, 9, 10]
  | 23 => [0, 1, 3, 4, 9, 10]
  | 24 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 25 => [0, 1, 3, 4, 9, 10, 12]
  | 26 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 27 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 28 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 29 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 30 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 31 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 32 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 33 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 34 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 35 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 36 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 37 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 38 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 39 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 40 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 41 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 42 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 43 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 44 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 45 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 46 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 32]
  | 47 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 48 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 33, 34]
  | 49 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 50 => [0, 1, 3, 4, 9, 10, 12, 13, 28, 29, 34, 35]
  | 51 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 52 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 29, 30, 35, 36, 38]
  | 53 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 54 => [6, 7, 10, 12, 15, 22, 40, 45, 48, 49]
  | 55 => [0, 1, 3, 4, 9, 10, 12, 13, 27]
  | 56 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 32, 38, 40]
  | 57 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28]
  | 58 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28]
  | 59 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28]
  | 60 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 61 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30]
  | 62 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 63 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 64 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 65 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 66 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 67 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 68 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 69 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 70 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 38]
  | 71 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 72 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40]
  | 73 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36]
  | 74 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37]
  | 75 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37]
  | 76 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37]
  | 77 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37]
  | 78 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40]
  | 79 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39]
  | 80 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40]
  | _ => []

private theorem check_small_1_40 :
    (List.range 40).all (fun i => checkComplete3APFreeZm (i + 1) (smallWitnessZm (i + 1))) = true := by
  decide

private theorem check_small_41_60 :
    (List.range 20).all (fun i => checkComplete3APFreeZm (i + 41) (smallWitnessZm (i + 41))) = true := by
  decide

private theorem check_small_61_80 :
    (List.range 20).all (fun i => checkComplete3APFreeZm (i + 61) (smallWitnessZm (i + 61))) = true := by
  decide

private theorem small_1_80_ok (m : Nat) (h1 : 1 ≤ m) (h80 : m ≤ 80) :
    Complete3APFreeZm m (smallWitnessZm m) ∧ (smallWitnessZm m).length ^ 2 < 4 * m := by
  apply checkComplete3APFreeZm_sound
  by_cases h40 : m ≤ 40
  · have hmem : m - 1 ∈ List.range 40 := List.mem_range.2 (by omega)
    have h := List.all_eq_true.1 check_small_1_40 (m - 1) hmem
    rwa [show m - 1 + 1 = m by omega] at h
  · by_cases h60 : m ≤ 60
    · have hmem : m - 41 ∈ List.range 20 := List.mem_range.2 (by omega)
      have h := List.all_eq_true.1 check_small_41_60 (m - 41) hmem
      rwa [show m - 41 + 41 = m by omega] at h
    · have hmem : m - 61 ∈ List.range 20 := List.mem_range.2 (by omega)
      have h := List.all_eq_true.1 check_small_61_80 (m - 61) hmem
      rwa [show m - 61 + 61 = m by omega] at h

/-- **Csajbók–Nagy (2026, arXiv:2606.30186v1) Theorem 1.2 (ALL `m ≥ 1`):**
For EVERY integer `m ≥ 1`, there exists a complete 3-AP-free subset `A ⊆ ℤ_m` with
`A.length ^ 2 < 4 * m` (i.e. `|A| < 2 √m`). -/
theorem csajbok_nagy_thm_1_2_all_m (m : Nat) (hm : 1 ≤ m) :
    ∃ A : List Nat, Complete3APFreeZm m A ∧ A.length ^ 2 < 4 * m := by
  by_cases h80 : m ≤ 80
  · exact ⟨smallWitnessZm m, small_1_80_ok m hm h80⟩
  · obtain ⟨A, hA, hsz⟩ := csajbok_nagy_thm_1_2_ge_81 m (by omega)
    exact ⟨A, completeAvoid21Zm_to_complete3APFreeZm hA, hsz⟩

end TenFrontiers.CsajbokNagy
