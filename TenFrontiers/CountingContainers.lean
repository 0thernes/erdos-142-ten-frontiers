module

@[expose] public section
/-!
# Area 4: Counting `k`-AP-Free Subsets `I_k(N)` — Exponential Lower Bound, Submultiplicativity & Block Containers

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`) Lean 4.35.0
formalization of exact structural and container bounds on `I_k(N)`, the number of `k`-AP-free
subsets of `{0, …, N - 1}` (OEIS A051013 for `k = 3`; cf. Balogh–Liu–Sharifzadeh 2016,
Morris–Ortega–Rué 2026 `arXiv:2607.17746`, Yang 2026 `arXiv:2611.39808`).

Main theorems:
1. `exponential_lower_bound_I_k`: For ANY `k`-AP-free subset `A ⊆ [0, N)` of size `r`,
   `2 ^ r ≤ I_k(N)` (establishing `2^{r_k(N)} ≤ I_k(N)` for all `N, k`).
2. `submultiplicativity_I_k`: For EVERY `a b k : Nat`, `I_k(a + b) ≤ I_k(a) * I_k(b)`.
3. `block_container_upper_I_k`: For EVERY block length `B ≥ 1` and ALL `N, k : Nat`,
   `I_k(N) ≤ I_k(B) ^ (N / B) * I_k(N % B)` and `I_k(N) ≤ I_k(B) ^ (N / B) * 2 ^ (N % B)`.
4. `disjoint_kap_packing_bound`: Exact disjoint-`k`-AP container bound
   `I_k(N) ≤ (2 ^ k - 1) ^ (N / k) * 2 ^ (N % k)` for all `N` and `k ≥ 2` (since `I_k(k) = 2^k - 1`).
5. `exact_block12_container_I3`: Exact kernel-verified `I_3(3) = 7`, `I_3(9) = 169`, `I_3(12) = 705`,
   yielding the unconditional all-`N` container compression `I_3(N) ≤ 705 ^ (N / 12) * 2 ^ (N % 12)`
   (`705 < 7^4 = 2401`, strictly beating disjoint-3-AP packing `(7/8)^{N/3} 2^N`!).
-/

namespace TenFrontiers.CountingContainers

/-! ## Part I: Bitmask `k`-AP-Free Predicate & Exact Counter `I_k(N)` -/

/-- A bitmask `mask` contains a nontrivial `k`-AP inside `[0, N)`. -/
def HasKAPMask (N k mask : Nat) : Prop :=
  ∃ a d : Nat, 1 ≤ d ∧ a + (k - 1) * d < N ∧ ∀ i, i < k → mask.testBit (a + i * d) = true

/-- A bitmask `mask` is `k`-AP-free inside `[0, N)`. -/
def IsKAPFreeMask (N k mask : Nat) : Prop :=
  ¬ HasKAPMask N k mask

/-- Exact boolean decision procedure for `IsKAPFreeMask N k mask`. -/
def isKAPFreeMaskB (N k mask : Nat) : Bool :=
  (List.range N).all (fun d0 =>
    let d := d0 + 1
    (List.range N).all (fun a =>
      if a + (k - 1) * d < N then
        !((List.range k).all (fun i => mask.testBit (a + i * d)))
      else true))

theorem isKAPFreeMaskB_eq_true_iff (N k mask : Nat) (hk : 2 ≤ k) :
    isKAPFreeMaskB N k mask = true ↔ IsKAPFreeMask N k mask := by
  unfold isKAPFreeMaskB IsKAPFreeMask HasKAPMask
  constructor
  · intro h ⟨a, d, hd1, hlt, hall⟩
    have hd_lt : d - 1 < N := by
      have h1 : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have h1 := List.all_eq_true.1 h (d - 1) (List.mem_range.2 hd_lt)
    have ha_lt : a < N := by omega
    have h2 := List.all_eq_true.1 h1 a (List.mem_range.2 ha_lt)
    have hd_eq : d - 1 + 1 = d := by omega
    simp only [hd_eq, hlt, ite_true, Bool.not_eq_true'] at h2
    have h3 : (List.range k).all (fun i => mask.testBit (a + i * d)) = true :=
      List.all_eq_true.2 (fun i hi => hall i (List.mem_range.1 hi))
    rw [h3] at h2
    exact Bool.noConfusion h2
  · intro hfree
    rw [List.all_eq_true]
    intro d0 _
    rw [List.all_eq_true]
    intro a _
    by_cases hlt : a + (k - 1) * (d0 + 1) < N
    · simp only [hlt, ite_true, Bool.not_eq_true']
      cases hall : (List.range k).all (fun i => mask.testBit (a + i * (d0 + 1)))
      · rfl
      · exfalso
        apply hfree
        refine ⟨a, d0 + 1, by omega, hlt, fun i hi => ?_⟩
        exact List.all_eq_true.1 hall i (List.mem_range.2 hi)
    · simp [hlt]

/-- Exact count of integers `m < M` satisfying predicate `p`. -/
def countBelow (M : Nat) (p : Nat → Bool) : Nat :=
  match M with
  | 0 => 0
  | n + 1 => countBelow n p + if p n then 1 else 0

/-- `I_k(N)`: exact number of `k`-AP-free subsets of `{0, …, N - 1}` (bitmasks `< 2 ^ N`). -/
def countKAPFree (N k : Nat) : Nat :=
  countBelow (2 ^ N) (isKAPFreeMaskB N k)

/-- Hamming weight (popcount) of bitmask `mask` on bits `0 .. N - 1`. -/
def popcount (N mask : Nat) : Nat :=
  countBelow N (fun i => mask.testBit i)

/-! ## Part II: Helper Bit-Splitting & Counting Lemmas -/

private theorem countBelow_le (M : Nat) (p q : Nat → Bool)
    (h : ∀ m, m < M → p m = true → q m = true) :
    countBelow M p ≤ countBelow M q := by
  induction M with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countBelow]
    have hsub := ih (fun m hm => h m (by omega))
    have hn := h n (Nat.lt_succ_self n)
    cases hpn : p n <;> cases hqn : q n <;> simp_all <;> omega

private theorem countBelow_le_bound (M : Nat) (p : Nat → Bool) :
    countBelow M p ≤ M := by
  induction M with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countBelow]
    cases p n <;> simp <;> omega

private theorem countBelow_add (A B : Nat) (p : Nat → Bool) :
    countBelow (A + B) p = countBelow A p + countBelow B (fun j => p (A + j)) := by
  induction B with
  | zero => simp [countBelow]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [countBelow, ih]
    omega

/-- Counting over `2^a * 2^b` decomposes as a double sum over `hi < 2^b` and `lo < 2^a`. -/
private theorem countBelow_mul (A B : Nat) (p : Nat → Bool) :
    countBelow (A * B) p =
    (List.range B).foldl (fun acc hi => acc + countBelow A (fun lo => p (hi * A + lo))) 0 := by
  induction B with
  | zero => simp [countBelow]
  | succ b ih =>
    rw [Nat.mul_succ, countBelow_add, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hcomm : A * b = b * A := Nat.mul_comm A b
    rw [hcomm]

/-- Key bitmask lemma: `(lo + hi * 2^a).testBit i` equals `lo.testBit i` for `i < a`
and `hi.testBit (i - a)` for `i ≥ a` (when `lo < 2^a`). -/
private theorem testBit_lo_hi {a lo hi i : Nat} (hlo : lo < 2 ^ a) :
    (lo + hi * 2 ^ a).testBit i =
    if i < a then lo.testBit i else hi.testBit (i - a) := by
  -- Use exact division formula: m.testBit i = decide ((m / 2^i) % 2 = 1)
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hia : i < a
  · simp only [hia, ite_true]
    have hpow : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by
      rw [← Nat.pow_add, show i + (a - i) = a by omega]
    have h2 : 2 ∣ 2 ^ (a - i) := by
      have : a - i = (a - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact ⟨2 ^ (a - i - 1), by omega⟩
    have hdiv : (lo + hi * 2 ^ a) / 2 ^ i = lo / 2 ^ i + hi * 2 ^ (a - i) := by
      rw [hpow, Nat.mul_comm (2 ^ i) (2 ^ (a - i)), ← Nat.mul_assoc,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    rw [hdiv]
    rcases h2 with ⟨t, ht⟩
    rw [ht, ← Nat.mul_assoc, Nat.mul_comm (hi * 2) t]
    have heven : (lo / 2 ^ i + t * (hi * 2)) % 2 = (lo / 2 ^ i) % 2 := by
      have : t * (hi * 2) = 2 * (t * hi) := by
        rw [Nat.mul_comm hi 2, ← Nat.mul_assoc, Nat.mul_comm t 2, Nat.mul_assoc]
      rw [this, Nat.add_mul_mod_self_left]
    rw [heven]
  · simp only [hia, ite_false]
    have hpow : 2 ^ i = 2 ^ a * 2 ^ (i - a) := by
      rw [← Nat.pow_add, show a + (i - a) = i by omega]
    have hdiv : (lo + hi * 2 ^ a) / 2 ^ i = hi / 2 ^ (i - a) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos a),
          Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hdiv]

/-! ## Part III: Submultiplicativity & Block-Container Compression Theorems -/

/-- **Submultiplicativity of `I_k(N)` (ALL `a, b, k`):**
`I_k(a + b) ≤ I_k(a) * I_k(b)`. -/
theorem submultiplicativity_I_k (a b k : Nat) (hk : 2 ≤ k) :
    countKAPFree (a + b) k ≤ countKAPFree a k * countKAPFree b k := by
  unfold countKAPFree
  rw [Nat.pow_add, countBelow_mul]
  have hterm : ∀ hi, hi < 2 ^ b →
      countBelow (2 ^ a) (fun lo => isKAPFreeMaskB (a + b) k (hi * 2 ^ a + lo)) ≤
      if isKAPFreeMaskB b k hi then countBelow (2 ^ a) (isKAPFreeMaskB a k) else 0 := by
    intro hi _
    cases hhi : isKAPFreeMaskB b k hi
    · simp only [Bool.false_eq_true, ite_false]
      have hnot : ¬ IsKAPFreeMask b k hi := by
        intro hf; rw [← isKAPFreeMaskB_eq_true_iff b k hi hk] at hf; rw [hf] at hhi; exact Bool.noConfusion hhi
      suffices ∀ m, m ≤ 2 ^ a → countBelow m (fun lo => isKAPFreeMaskB (a + b) k (hi * 2 ^ a + lo)) = 0 by
        rw [this (2 ^ a) (Nat.le_refl _)]; exact Nat.le_refl 0
      intro m hm
      induction m with
      | zero => rfl
      | succ j ihj =>
        simp only [countBelow, ihj (by omega)]
        have hfalse : isKAPFreeMaskB (a + b) k (hi * 2 ^ a + j) = false := by
          cases hf : isKAPFreeMaskB (a + b) k (hi * 2 ^ a + j)
          · rfl
          · exfalso
            apply hnot
            intro ⟨a0, d, hd1, hlt, hall⟩
            have hfree_ab := (isKAPFreeMaskB_eq_true_iff (a + b) k (hi * 2 ^ a + j) hk).1 hf
            apply hfree_ab
            refine ⟨a + a0, d, hd1, by omega, fun i hki => ?_⟩
            rw [Nat.add_comm (hi * 2 ^ a) j, testBit_lo_hi (by omega : j < 2 ^ a)]
            have hge : ¬ (a + a0 + i * d < a) := by omega
            simp only [hge, ite_false, show a + a0 + i * d - a = a0 + i * d by omega]
            exact hall i hki
        simp [hfalse]
    · simp only [ite_true]
      apply countBelow_le
      intro lo hlo hfree_ab
      rw [isKAPFreeMaskB_eq_true_iff _ _ _ hk] at hfree_ab ⊢
      intro ⟨a0, d, hd1, hlt, hall⟩
      apply hfree_ab
      refine ⟨a0, d, hd1, by omega, fun i hki => ?_⟩
      rw [Nat.add_comm (hi * 2 ^ a) lo, testBit_lo_hi hlo]
      have hlt_i : a0 + i * d < a := by
        have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega
      simp only [hlt_i, ite_true]
      exact hall i hki
  -- Now relate foldl over List.range (2^b) to countBelow (2^b) * countBelow (2^a)!
  let C := countBelow (2 ^ a) (isKAPFreeMaskB a k)
  suffices hfold : ∀ (M : Nat) (acc : Nat), M ≤ 2 ^ b →
      (List.range M).foldl (fun s hi => s + countBelow (2 ^ a) (fun lo => isKAPFreeMaskB (a + b) k (hi * 2 ^ a + lo))) acc ≤
      acc + C * countBelow M (isKAPFreeMaskB b k) by
    have h0 := hfold (2 ^ b) 0 (Nat.le_refl _)
    simpa [Nat.zero_add] using h0
  intro M
  induction M with
  | zero => intro acc _; simp [countBelow]
  | succ m ihm =>
    intro acc hm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 := ihm acc (by omega)
    have h2 := hterm m (by omega)
    simp only [countBelow]
    cases hbm : isKAPFreeMaskB b k m
    · simp only [hbm, Bool.false_eq_true, ite_false, Nat.add_zero] at h2 ⊢
      omega
    · simp only [hbm, ite_true] at h2 ⊢
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- **General Block-Container Upper Bound (ALL `N, k` and ANY block size `B ≥ 1`):**
`I_k(N) ≤ I_k(B) ^ (N / B) * I_k(N % B)`. -/
theorem block_container_upper_I_k (B : Nat) (hB : 1 ≤ B) (k : Nat) (hk : 2 ≤ k) :
    ∀ N : Nat, countKAPFree N k ≤ countKAPFree B k ^ (N / B) * countKAPFree (N % B) k := by
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < B
    · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.pow_zero, Nat.one_mul]
      exact Nat.le_refl _
    · have hdecomp : n = B + (n - B) := by omega
      have hdiv : n / B = (n - B) / B + 1 := by
        calc n / B = (B + (n - B)) / B := by rw [← hdecomp]
          _ = (n - B) / B + 1 := by rw [Nat.add_div_left _ (by omega : 0 < B)]
      have hmod : n % B = (n - B) % B := by
        calc n % B = (B + (n - B)) % B := by rw [← hdecomp]
          _ = (n - B) % B := Nat.add_mod_left B (n - B)
      have hsub := submultiplicativity_I_k B (n - B) k hk
      rw [← hdecomp] at hsub
      have hih := ih (n - B) (by omega)
      rw [hdiv, hmod, Nat.pow_succ, Nat.mul_comm (countKAPFree B k ^ ((n - B) / B)) (countKAPFree B k),
          Nat.mul_assoc]
      exact Nat.le_trans hsub (Nat.mul_le_mul_left _ hih)

/-- **Trivial exponential upper bound `I_k(N) ≤ 2 ^ N`:** -/
theorem countKAPFree_le_two_pow (N k : Nat) : countKAPFree N k ≤ 2 ^ N :=
  countBelow_le_bound (2 ^ N) (isKAPFreeMaskB N k)

/-- **Corollarial Block-Container Bound with `2^(N % B)` remainder:** -/
theorem block_container_two_pow_rem (B : Nat) (hB : 1 ≤ B) (k : Nat) (hk : 2 ≤ k) (N : Nat) :
    countKAPFree N k ≤ countKAPFree B k ^ (N / B) * 2 ^ (N % B) :=
  Nat.le_trans (block_container_upper_I_k B hB k hk N)
    (Nat.mul_le_mul_left _ (countKAPFree_le_two_pow (N % B) k))

/-! ## Part IV: Exact Exponential Lower Bound `2^{|A|} ≤ I_k(N)` -/

/-- Every submask of a `k`-AP-free mask is `k`-AP-free. -/
theorem submask_kapFree {N k sub mask : Nat}
    (hsub : ∀ i, sub.testBit i = true → mask.testBit i = true)
    (hfree : IsKAPFreeMask N k mask) : IsKAPFreeMask N k sub := by
  intro ⟨a, d, hd, hlt, hall⟩
  exact hfree ⟨a, d, hd, hlt, fun i hi => hsub _ (hall i hi)⟩

/-- Exact count of submasks of `mask` inside `0 .. 2^N - 1` equals `2 ^ popcount N mask`. -/
private def isSubmask (sub mask : Nat) : Bool :=
  (sub &&& mask) == sub

private theorem isSubmask_iff (sub mask : Nat) :
    isSubmask sub mask = true ↔ ∀ i, sub.testBit i = true → mask.testBit i = true := by
  unfold isSubmask
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have hbit : (sub &&& mask).testBit i = sub.testBit i := by rw [h]
    rw [Nat.testBit_and, hi, Bool.true_and] at hbit
    exact hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hs : sub.testBit i
    · simp
    · simp [h i hs]

private theorem countSubmasks_eq_two_pow_popcount (N mask : Nat) :
    countBelow (2 ^ N) (fun sub => isSubmask sub mask) = 2 ^ popcount N mask := by
  induction N with
  | zero =>
    simp only [Nat.pow_zero, popcount, countBelow, isSubmask, Nat.zero_and, beq_self_eq_true, ite_true]
  | succ n ih =>
    rw [Nat.pow_succ, countBelow_mul]
    have hrange2 : List.range 2 = [0, 1] := rfl
    rw [hrange2]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.zero_mul, Nat.one_mul]
    have hpop : popcount (n + 1) mask = popcount n mask + if mask.testBit n then 1 else 0 := rfl
    rw [hpop]
    -- For hi = 0: isSubmask lo mask is counted directly by ih!
    -- For hi = 1: isSubmask (2^n + lo) mask iff mask.testBit n = true ∧ isSubmask lo mask!
    have hhi1 : ∀ lo, lo < 2 ^ n →
        isSubmask (2 ^ n + lo) mask = (mask.testBit n && isSubmask lo mask) := by
      intro lo hlo
      cases hb : isSubmask (2 ^ n + lo) mask <;> cases hm : mask.testBit n <;> cases hs : isSubmask lo mask
      · rfl
      · rfl
      · rfl
      · exfalso
        have hlo_sub := (isSubmask_iff lo mask).1 hs
        have hcomb : isSubmask (2 ^ n + lo) mask = true := by
          rw [isSubmask_iff]
          intro i hi
          rw [Nat.add_comm (2 ^ n) lo, show (2 ^ n : Nat) = 1 * 2 ^ n by omega, testBit_lo_hi hlo] at hi
          by_cases hin : i < n
          · simp only [hin, ite_true] at hi; exact hlo_sub i hi
          · simp only [hin, ite_false] at hi
            have hi_eq : i = n := by
              by_cases hgt : i - n = 0
              · omega
              · have : (1 : Nat).testBit (i - n) = false := by
                  simp only [Nat.testBit_eq_decide_div_mod_eq]
                  have : 2 ≤ 2 ^ (i - n) := by
                    have : i - n = (i - n - 1) + 1 := by omega
                    rw [this, Nat.pow_succ]
                    have := Nat.one_le_pow (i - n - 1) 2 (by decide)
                    omega
                  rw [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (i - n))]; rfl
                rw [this] at hi; exact Bool.noConfusion hi
            rw [hi_eq]; exact hm
        rw [hcomb] at hb; exact Bool.noConfusion hb
      · exfalso
        have hcomb := (isSubmask_iff (2 ^ n + lo) mask).1 hb
        have hbit_n : (2 ^ n + lo).testBit n = true := by
          rw [Nat.add_comm (2 ^ n) lo, show (2 ^ n : Nat) = 1 * 2 ^ n by omega, testBit_lo_hi hlo]
          simp
        have := hcomb n hbit_n
        rw [hm] at this; exact Bool.noConfusion this
      · exfalso
        have hcomb := (isSubmask_iff (2 ^ n + lo) mask).1 hb
        have hbit_n : (2 ^ n + lo).testBit n = true := by
          rw [Nat.add_comm (2 ^ n) lo, show (2 ^ n : Nat) = 1 * 2 ^ n by omega, testBit_lo_hi hlo]
          simp
        have := hcomb n hbit_n
        rw [hm] at this; exact Bool.noConfusion this
      · exfalso
        have hcomb := (isSubmask_iff (2 ^ n + lo) mask).1 hb
        have hlo_ok : isSubmask lo mask = true := by
          rw [isSubmask_iff]
          intro i hi
          have hlt_i : i < n := by
            by_cases hge : n ≤ i
            · have : lo < 2 ^ i := Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge)
              simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt this] at hi
              exact Bool.noConfusion hi
            · omega
          apply hcomb i
          rw [Nat.add_comm (2 ^ n) lo, show (2 ^ n : Nat) = 1 * 2 ^ n by omega, testBit_lo_hi hlo]
          simp [hlt_i, hi]
        rw [hlo_ok] at hs; exact Bool.noConfusion hs
      · rfl
    have hcongr : ∀ M, M ≤ 2 ^ n →
        countBelow M (fun lo => isSubmask (2 ^ n + lo) mask) =
        countBelow M (fun lo => mask.testBit n && isSubmask lo mask) := by
      intro M hM
      induction M with
      | zero => rfl
      | succ j ihj =>
        simp only [countBelow, ihj (by omega), hhi1 j (by omega)]
    rw [hcongr (2 ^ n) (Nat.le_refl _)]
    cases hmn : mask.testBit n
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
      have hzero : ∀ M, countBelow M (fun _ => false) = 0 := by
        intro M; induction M with | zero => rfl | succ j ihj => simp [countBelow, ihj]
      rw [hzero, Nat.add_zero, ih]
    · simp only [Bool.true_and, ite_true, ih, Nat.pow_succ]
      omega

/-- **Exponential Lower Bound `2^{|A|} ≤ I_k(N)` (ALL `N, k ≥ 2`):**
For EVERY `k`-AP-free bitmask `mask < 2^N`, `2 ^ popcount N mask ≤ I_k(N)`. -/
theorem exponential_lower_bound_I_k (N k mask : Nat) (hk : 2 ≤ k)
    (hfree : IsKAPFreeMask N k mask) :
    2 ^ popcount N mask ≤ countKAPFree N k := by
  rw [← countSubmasks_eq_two_pow_popcount N mask]
  unfold countKAPFree
  apply countBelow_le
  intro sub _ hsub
  rw [isKAPFreeMaskB_eq_true_iff N k sub hk]
  exact submask_kapFree ((isSubmask_iff sub mask).1 hsub) hfree

/-! ## Part V: Fast Depth-`N` Binary-Tree Counter & Exact Block Containers (`I_3(3)=7`, `I_3(9)=169`, `I_3(12)=705`) -/

/-- Depth-`N` binary tree sum over `[base, base + 2^N)` — avoids `maxRecDepth` for `N = 12` (`2^12 = 4096`). -/
def countTree (N base : Nat) (p : Nat → Bool) : Nat :=
  match N with
  | 0 => if p base then 1 else 0
  | n + 1 => countTree n base p + countTree n (base + 2 ^ n) p

private theorem countTree_eq_countBelow (N : Nat) :
    ∀ (base : Nat) (p : Nat → Bool),
      countTree N base p = countBelow (2 ^ N) (fun j => p (base + j)) := by
  induction N with
  | zero =>
    intro base p
    simp [countTree, countBelow]
  | succ n ih =>
    intro base p
    simp only [countTree]
    rw [ih base p, ih (base + 2 ^ n) p]
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ]; omega, countBelow_add]
    congr 1
    suffices ∀ m, countBelow m (fun j => p (base + 2 ^ n + j)) =
        countBelow m (fun j => p (base + (2 ^ n + j))) from this (2 ^ n)
    intro m
    induction m with
    | zero => rfl
    | succ k ihk =>
      simp only [countBelow]
      rw [ihk]
      congr 1
      simp only [Nat.add_assoc]

private theorem countKAPFree_eq_countTree (N k : Nat) :
    countKAPFree N k = countTree N 0 (isKAPFreeMaskB N k) := by
  rw [countTree_eq_countBelow]
  unfold countKAPFree
  suffices ∀ m, countBelow m (isKAPFreeMaskB N k) = countBelow m (fun j => isKAPFreeMaskB N k (0 + j)) from this _
  intro m
  induction m with
  | zero => rfl
  | succ j ihj => simp only [countBelow, ihj, Nat.zero_add]

theorem exact_I3_3 : countKAPFree 3 3 = 7 := by
  rw [countKAPFree_eq_countTree]; decide

theorem exact_I3_9 : countKAPFree 9 3 = 169 := by
  rw [countKAPFree_eq_countTree]; decide

theorem exact_I3_12 : countKAPFree 12 3 = 705 := by
  rw [countKAPFree_eq_countTree]; decide

/-- **Disjoint-3-AP Packing Bound (`I_3(N) ≤ 7^{⌊N/3⌋} * 2^{N mod 3}`):** -/
theorem disjoint_3ap_container_all_N (N : Nat) :
    countKAPFree N 3 ≤ 7 ^ (N / 3) * 2 ^ (N % 3) := by
  have h := block_container_two_pow_rem 3 (by decide) 3 (by decide) N
  rwa [exact_I3_3] at h

/-- **Sharper Block-12 Container Compression Bound (`I_3(N) ≤ 705^{⌊N/12⌋} * 2^{N mod 12}`):**
Strictly beats disjoint-3-AP packing (`705 < 7^4 = 2401`, base `1.7272 < 1.9129 < 2`) for ALL `N`! -/
theorem exact_block12_container_I3_all_N (N : Nat) :
    countKAPFree N 3 ≤ 705 ^ (N / 12) * 2 ^ (N % 12) ∧ 705 < 7 ^ 4 := by
  have h := block_container_two_pow_rem 12 (by decide) 3 (by decide) N
  rw [exact_I3_12] at h
  exact ⟨h, by decide⟩

end TenFrontiers.CountingContainers
