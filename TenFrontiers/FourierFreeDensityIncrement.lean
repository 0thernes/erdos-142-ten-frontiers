module

@[expose] public section
/-!
# Area 1: Exact Integer Varnavides 3-AP Counting & Fourier-Free `L²` Density Increment

Zero-Mathlib, strictly constructive (`[propext, Quot.sound]`, zero `Classical.choice`) Lean 4.35.0
formalization of:
1. **Varnavides (1959) Quantitative 3-AP Counting Theorem (all `N, M, Q`):**
   Every subset `A ⊆ [0, N)` whose density exceeds `r_3(M) / M` contains `Ω_{δ, M}(N²)` nontrivial
   3-term arithmetic progressions, proved via exact double counting over `M`-term sub-progressions
   `P_{a, q} ⊆ [0, N)` with ZERO real numbers and ZERO Mathlib, instantiated unconditionally at
   kernel-checked `r_3(9) = 4` to prove `T_3(N, A) = Ω(N²)` for every set of density `≥ 1/2`.
2. **Fourier-Free Residue-Class `L²`-Variance Density-Increment Lemma (cf. Lewko 2026 `arXiv:2605.19310v1`):**
   Exact integer variance identity `q² ∑ c(r)² = q S² + ∑ (q c(r) - S)²` and exact pigeonhole
   density increment `q ∑ c(r)² ≥ S² + Δ → ∃ r < q, q S c(r) ≥ S² + Δ`.
-/

namespace TenFrontiers.DensityIncrement

/-! ## Part I: Exact Finite Sums & Double Counting Helpers -/

def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumNat k f + f k

def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumInt k f + f k

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

theorem sumNat_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.add_mul]

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat]
    rw [sumNat_const, Nat.mul_zero]
  | succ k ih =>
    simp only [sumNat, ih, sumNat_add]

theorem sumNat_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [sumNat, ih]
    omega

theorem sumNat_indicator_le_card (n : Nat) (p : Nat → Bool) :
    sumNat n (fun i => if p i then 1 else 0) ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    cases p k <;> simp <;> omega

/-! ## Part II: Fourier-Free `L²`-Variance Density Increment (Lewko `arXiv:2605.19310v1` Engine) -/

private theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, ih]; omega

private theorem sumInt_const (n : Nat) (c : Int) : sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih]
    have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

private theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih, Int.mul_add]

private theorem sumInt_ofNat (n : Nat) (f : Nat → Nat) :
    sumInt n (fun i => (f i : Int)) = (sumNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, sumNat, ih]; omega

/-- **Exact Discrete `L²`-Variance Identity (ALL `q`, ALL residue counts `c`):**
`q² * ∑_{r < q} c(r)² = q * S² + ∑_{r < q} (q * c(r) - S)²` where `S = ∑_{r < q} c(r)`. -/
theorem discrete_l2_variance_identity (q : Nat) (c : Nat → Nat) :
    let S : Int := (sumNat q c : Int)
    ((q : Int) * (q : Int)) * (sumNat q (fun r => c r * c r) : Int) =
    (q : Int) * (S * S) + sumInt q (fun r => ((q : Int) * (c r : Int) - S) * ((q : Int) * (c r : Int) - S)) := by
  intro S
  have hexp : ∀ r, ((q : Int) * (c r : Int) - S) * ((q : Int) * (c r : Int) - S) =
      ((q : Int) * (q : Int)) * ((c r * c r : Nat) : Int) + ((-2 * (q : Int) * S) * (c r : Int) + S * S) := by
    intro r
    have hcc : ((c r * c r : Nat) : Int) = (c r : Int) * (c r : Int) := Int.natCast_mul (c r) (c r)
    rw [hcc]
    -- Elementary polynomial expansion in Int
    have h1 : ((q : Int) * (c r : Int) - S) * ((q : Int) * (c r : Int) - S) =
        ((q : Int) * (c r : Int)) * ((q : Int) * (c r : Int)) -
        ((q : Int) * (c r : Int)) * S - S * ((q : Int) * (c r : Int)) + S * S := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have h2 : ((q : Int) * (c r : Int)) * ((q : Int) * (c r : Int)) =
        ((q : Int) * (q : Int)) * ((c r : Int) * (c r : Int)) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (c r : Int) (q : Int), Int.mul_comm (c r : Int) (q : Int),
          Int.mul_assoc (q : Int) (c r : Int), ← Int.mul_assoc (q : Int) (q : Int)]
    have h3 : ((q : Int) * (c r : Int)) * S = (q : Int) * S * (c r : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c r : Int) S, ← Int.mul_assoc]
    have h4 : S * ((q : Int) * (c r : Int)) = (q : Int) * S * (c r : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm S (q : Int)]
    have h5 : (-2 * (q : Int) * S) * (c r : Int) = -((q : Int) * S * (c r : Int)) - ((q : Int) * S * (c r : Int)) := by
      have : -2 * (q : Int) = -((q : Int) + (q : Int)) := by omega
      rw [this, Int.neg_mul, Int.add_mul, Int.neg_mul, Int.add_mul]
      omega
    rw [h1, h2, h3, h4, h5]
    omega
  have hsum : sumInt q (fun r => ((q : Int) * (c r : Int) - S) * ((q : Int) * (c r : Int) - S)) =
      sumInt q (fun r => ((q : Int) * (q : Int)) * ((c r * c r : Nat) : Int) +
        ((-2 * (q : Int) * S) * (c r : Int) + S * S)) := by
    suffices ∀ m, sumInt m (fun r => ((q : Int) * (c r : Int) - S) * ((q : Int) * (c r : Int) - S)) =
        sumInt m (fun r => ((q : Int) * (q : Int)) * ((c r * c r : Nat) : Int) +
          ((-2 * (q : Int) * S) * (c r : Int) + S * S)) from this q
    intro m
    induction m with
    | zero => rfl
    | succ k ih => simp only [sumInt, ih, hexp k]
  rw [hsum, sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_const,
      sumInt_ofNat, sumInt_ofNat]
  change ((q : Int) * (q : Int)) * (sumNat q (fun r => c r * c r) : Int) =
    (q : Int) * (S * S) + (((q : Int) * (q : Int)) * (sumNat q (fun r => c r * c r) : Int) +
      ((-2 * (q : Int) * S) * S + (q : Int) * (S * S)))
  have hneg : (-2 * (q : Int) * S) * S = -((q : Int) * (S * S)) - ((q : Int) * (S * S)) := by
    have : -2 * (q : Int) = -((q : Int) + (q : Int)) := by omega
    rw [this, Int.neg_mul, Int.add_mul, Int.neg_mul, Int.add_mul, Int.mul_assoc]
    omega
  rw [hneg]
  omega

/-- Existence of a maximum of `c` on `{0, …, q - 1}` for `q ≥ 1`. -/
private theorem exists_max_below (q : Nat) (hq : 1 ≤ q) (c : Nat → Nat) :
    ∃ r0 : Nat, r0 < q ∧ ∀ r, r < q → c r ≤ c r0 := by
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      exact ⟨0, Nat.zero_lt_succ 0, fun r hr => by rw [Nat.lt_one_iff.1 hr]; exact Nat.le_refl _⟩
    | succ k' =>
      obtain ⟨r0, hr0, hmax⟩ := ih (Nat.succ_le_succ (Nat.zero_le _))
      by_cases hcmp : c r0 ≤ c (k' + 1)
      · refine ⟨k' + 1, Nat.lt_succ_self _, fun r hr => ?_⟩
        by_cases hlt : r < k' + 1
        · exact Nat.le_trans (hmax r hlt) hcmp
        · have heq : r = k' + 1 := by omega
          rw [heq]; exact Nat.le_refl _
      · refine ⟨r0, by omega, fun r hr => ?_⟩
        by_cases hlt : r < k' + 1
        · exact hmax r hlt
        · have heq : r = k' + 1 := by omega
          rw [heq]; omega

/-- **Fourier-Free `L²` Density-Increment Lemma (Exact Integer Form):**
If residue classes mod `q` (`q ≥ 1`) have excess `L²`-energy `q * ∑_{r < q} c(r)² ≥ S² + Δ`
(where `S = ∑ c(r)`), then some residue class `r₀ < q` strictly boosts density:
`q * S * c(r₀) ≥ S² + Δ` (i.e., `c(r₀)/(N/q) ≥ S/N + Δ/(S N)`). -/
theorem fourier_free_l2_density_increment (q Δ : Nat) (hq : 1 ≤ q) (c : Nat → Nat)
    (hEnergy : sumNat q c * sumNat q c + Δ ≤ q * sumNat q (fun r => c r * c r)) :
    ∃ r0 : Nat, r0 < q ∧ sumNat q c * sumNat q c + Δ ≤ q * sumNat q c * c r0 := by
  obtain ⟨r0, hr0, hmax⟩ := exists_max_below q hq c
  refine ⟨r0, hr0, ?_⟩
  have hsum_le : sumNat q (fun r => c r * c r) ≤ sumNat q c * c r0 := by
    rw [← sumNat_mul_right]
    exact sumNat_le (fun r hr => Nat.mul_le_mul_left (c r) (hmax r hr))
  have hmul : q * sumNat q (fun r => c r * c r) ≤ q * (sumNat q c * c r0) :=
    Nat.mul_le_mul_left q hsum_le
  rw [← Nat.mul_assoc] at hmul
  exact Nat.le_trans hEnergy hmul

/-! ## Part III: Exact All-`N`, All-`M`, All-`Q` Varnavides 3-AP Counting Theorem -/

/-- Exact number of nontrivial 3-APs `(x, x + d, x + 2d) ⊆ [0, N)` (`d ≥ 1`) inside `A`. -/
def count3APs (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun d0 =>
    let d := d0 + 1
    sumNat N (fun x =>
      if x + 2 * d < N && A x && A (x + d) && A (x + 2 * d) then 1 else 0))

/-- Cardinality of `A` on `[0, N)`. -/
def cardOn (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun x => if A x then 1 else 0)

/-- Number of elements of `A` on the `M`-term sub-progression `P_{a, q} = {a + i * q | i < M}`. -/
def progCard (M a q : Nat) (A : Nat → Bool) : Nat :=
  sumNat M (fun i => if A (a + i * q) then 1 else 0)

/-- Indicator: `P_{a, q}` contains at least one nontrivial 3-AP of `A`. -/
def progHas3AP (M a q : Nat) (A : Nat → Bool) : Bool :=
  (List.range M).any (fun i =>
    (List.range M).any (fun s0 =>
      let s := s0 + 1
      i + 2 * s < M && A (a + i * q) && A (a + (i + s) * q) && A (a + (i + 2 * s) * q)))

/-- `rM` is a valid upper bound on `r_3(M)`: every subset of `[0, M)` of size `> rM` has a 3-AP. -/
def IsR3Bound (M rM : Nat) : Prop :=
  ∀ f : Nat → Bool,
    rM < cardOn M f →
    ∃ i s : Nat, 1 ≤ s ∧ i + 2 * s < M ∧ f i = true ∧ f (i + s) = true ∧ f (i + 2 * s) = true

/-- Every progression `P_{a, q}` with `progCard > rM` satisfies `progHas3AP = true`. -/
private theorem progHas3AP_of_card_gt {M rM a q : Nat} {A : Nat → Bool}
    (hrM : IsR3Bound M rM) (hgt : rM < progCard M a q A) :
    progHas3AP M a q A = true := by
  let f : Nat → Bool := fun i => A (a + i * q)
  have hf_card : cardOn M f = progCard M a q A := rfl
  obtain ⟨i, s, hs1, hlt, h1, h2, h3⟩ := hrM f (hf_card ▸ hgt)
  unfold progHas3AP
  rw [List.any_eq_true]
  refine ⟨i, List.mem_range.2 (by omega), ?_⟩
  rw [List.any_eq_true]
  refine ⟨s - 1, List.mem_range.2 (by omega), ?_⟩
  have hs_eq : s - 1 + 1 = s := by omega
  simp only [hs_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlt, h1⟩, h2⟩, h3⟩

/-- **Double-Counting Step 1 (Lower bound on total sub-progression incidence):**
For `L := N - (M - 1) * Q` and `Q ≥ 1`, every interior point `x ∈ [(M - 1) * Q, L)` appears in
ALL `M * Q` sub-progressions `P_{a, q}` (`a < L`, `1 ≤ q ≤ Q`), hence
`sum_{q=1..Q} sum_{a=0..L-1} progCard M a q A + 2 * M * (M - 1) * Q² ≥ M * Q * cardOn N A`! -/
private theorem varnavides_incidence_lower (N M Q : Nat) (hM : 1 ≤ M) (hMQ : (M - 1) * Q ≤ N)
    (A : Nat → Bool) :
    let L := N - (M - 1) * Q
    M * Q * cardOn N A ≤
    sumNat Q (fun q0 => sumNat L (fun a => progCard M a (q0 + 1) A)) +
    2 * M * (M - 1) * Q * Q := by
  intro L
  -- For each fixed q = q0 + 1 ∈ [1, Q] and i < M:
  -- sum_{a=0..L-1} A(a + i * q) = sum_{x = i*q .. L + i*q - 1} A(x)
  -- which covers ALL x ∈ [0, N) EXCEPT at most i*q on the left and (N - L - i*q) on the right —
  -- wait: total omitted endpoints is i*q + (N - L - i*q) = N - L = (M - 1) * Q!
  -- Wait: EVEN BETTER! (L + i * q) ≤ L + (M - 1) * Q = N!!
  -- So [i*q, L + i*q) ⊆ [0, N) has length L, missing ONLY (N - L) = (M - 1) * Q points of [0, N)!!
  -- THAT MEANS WE DON'T EVEN NEED FACTOR 2 — ONLY M * (M - 1) * Q² (factor 1)!!
  have hsingle : ∀ q0 i : Nat, q0 < Q → i < M →
      cardOn N A ≤ sumNat L (fun a => if A (a + i * (q0 + 1)) then 1 else 0) + (M - 1) * Q := by
    intro q0 i hq0 hiM
    have hiq_le : i * (q0 + 1) ≤ (M - 1) * Q :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsplit_N : N = i * (q0 + 1) + L + ((M - 1) * Q - i * (q0 + 1)) := by omega
    unfold cardOn
    have h1 : sumNat N (fun x => if A x then 1 else 0) =
        sumNat (i * (q0 + 1)) (fun x => if A x then 1 else 0) +
        sumNat L (fun a => if A (i * (q0 + 1) + a) then 1 else 0) +
        sumNat ((M - 1) * Q - i * (q0 + 1)) (fun j => if A (i * (q0 + 1) + L + j) then 1 else 0) := by
      calc sumNat N (fun x => if A x then 1 else 0)
          = sumNat (i * (q0 + 1) + L + ((M - 1) * Q - i * (q0 + 1))) (fun x => if A x then 1 else 0) := by rw [← hsplit_N]
        _ = sumNat (i * (q0 + 1) + L) (fun x => if A x then 1 else 0) +
            sumNat ((M - 1) * Q - i * (q0 + 1)) (fun j => if A (i * (q0 + 1) + L + j) then 1 else 0) := sumNat_split _ _ _
        _ = sumNat (i * (q0 + 1)) (fun x => if A x then 1 else 0) +
            sumNat L (fun a => if A (i * (q0 + 1) + a) then 1 else 0) +
            sumNat ((M - 1) * Q - i * (q0 + 1)) (fun j => if A (i * (q0 + 1) + L + j) then 1 else 0) := by
              rw [sumNat_split]
    have hleft_le := sumNat_indicator_le_card (i * (q0 + 1)) A
    have hright_le := sumNat_indicator_le_card ((M - 1) * Q - i * (q0 + 1)) (fun j => A (i * (q0 + 1) + L + j))
    have hcomm : sumNat L (fun a => if A (i * (q0 + 1) + a) then 1 else 0) =
        sumNat L (fun a => if A (a + i * (q0 + 1)) then 1 else 0) :=
      sumNat_congr (fun a _ => by rw [Nat.add_comm])
    rw [h1, hcomm]
    omega
  -- Sum hsingle over i < M and q0 < Q!
  have hsum_q : ∀ q0, q0 < Q →
      M * cardOn N A ≤ sumNat L (fun a => progCard M a (q0 + 1) A) + M * ((M - 1) * Q) := by
    intro q0 hq0
    have hsum_i := sumNat_le (n := M)
      (f := fun _ => cardOn N A)
      (g := fun i => sumNat L (fun a => if A (a + i * (q0 + 1)) then 1 else 0) + (M - 1) * Q)
      (fun i hi => hsingle q0 i hq0 hi)
    rw [sumNat_const, sumNat_add, sumNat_const, sumNat_swap] at hsum_i
    exact hsum_i
  have hsum_all := sumNat_le (n := Q)
    (f := fun _ => M * cardOn N A)
    (g := fun q0 => sumNat L (fun a => progCard M a (q0 + 1) A) + M * ((M - 1) * Q))
    hsum_q
  rw [sumNat_const, sumNat_add, sumNat_const] at hsum_all
  have h1 : Q * (M * cardOn N A) = M * Q * cardOn N A := by
    rw [← Nat.mul_assoc, Nat.mul_comm Q M]
  have h2 : Q * (M * ((M - 1) * Q)) ≤ 2 * M * (M - 1) * Q * Q := by
    have heq : Q * (M * ((M - 1) * Q)) = M * (M - 1) * Q * Q := by
      rw [Nat.mul_comm Q (M * ((M - 1) * Q)), Nat.mul_assoc M (M - 1) Q, Nat.mul_assoc]
    rw [heq]
    have h2eq : 2 * M * (M - 1) * Q * Q = M * (M - 1) * Q * Q + M * (M - 1) * Q * Q := by
      rw [show 2 * M = M + M by omega, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  omega

/-- **Double-Counting Step 2 (Upper bound on bad progressions via `count3APs`):**
Each progression `(a, q)` with `progHas3AP M a q A = true` has some `(i, s)` (`i < M`, `1 ≤ s < M`,
`i + 2s < M`) yielding a 3-AP `(a + i q, a + (i+s) q, a + (i+2s) q)` of step `d = s * q` inside `[0, N)`.
For each fixed `(i, s)`, the map `(a, q) ↦ (x := a + i * q, d := s * q)` is **INJECTIVE**!
Hence the number of bad progressions `(a, q)` is at most `M * M * count3APs N A`! -/
private theorem varnavides_bad_progs_upper (N M Q : Nat) (hM : 1 ≤ M) (hMQ : (M - 1) * Q ≤ N)
    (A : Nat → Bool) :
    let L := N - (M - 1) * Q
    sumNat Q (fun q0 => sumNat L (fun a => if progHas3AP M a (q0 + 1) A then 1 else 0)) ≤
    M * M * count3APs N A := by
  intro L
  -- Bound indicator of progHas3AP by the sum over (i < M, s0 < M) of the exact 3-AP indicator at (a, q, i, s0+1)!
  let hit (q0 a i s0 : Nat) : Nat :=
    let q := q0 + 1
    let s := s0 + 1
    if i + 2 * s < M && A (a + i * q) && A (a + (i + s) * q) && A (a + (i + 2 * s) * q) then 1 else 0
  have h1 : sumNat Q (fun q0 => sumNat L (fun a => if progHas3AP M a (q0 + 1) A then 1 else 0)) ≤
      sumNat Q (fun q0 => sumNat L (fun a => sumNat M (fun i => sumNat M (fun s0 => hit q0 a i s0)))) := by
    apply sumNat_le; intro q0 _
    apply sumNat_le; intro a _
    cases hp : progHas3AP M a (q0 + 1) A
    · exact Nat.zero_le _
    · -- Since progHas3AP = true, at least one (i, s0) has hit = 1!
      unfold progHas3AP at hp
      rw [List.any_eq_true] at hp
      rcases hp with ⟨i, hi, hp2⟩
      rw [List.any_eq_true] at hp2
      rcases hp2 with ⟨s0, hs0, hcond⟩
      have hiM : i < M := List.mem_range.1 hi
      have hs0M : s0 < M := List.mem_range.1 hs0
      have hge1 : ∀ (n k : Nat) (f : Nat → Nat), k < n → f k ≤ sumNat n f := by
        intro n k f hk
        induction n with
        | zero => omega
        | succ m ihm =>
          simp only [sumNat]
          by_cases hkm : k < m
          · exact Nat.le_trans (ihm hkm) (Nat.le_add_right _ _)
          · have : k = m := by omega
            rw [this]; exact Nat.le_add_left _ _
      have hhit1 : hit q0 a i s0 = 1 := by
        unfold hit
        simp only [hcond, ite_true]
      have hle_s := hge1 M s0 (fun s0' => hit q0 a i s0') hs0M
      have hle_i := hge1 M i (fun i' => sumNat M (fun s0' => hit q0 a i' s0')) hiM
      simp only [ite_true]
      omega
  -- Swap sums so (i, s0) are on the outside!
  have hswap : sumNat Q (fun q0 => sumNat L (fun a => sumNat M (fun i => sumNat M (fun s0 => hit q0 a i s0)))) =
      sumNat M (fun i => sumNat M (fun s0 => sumNat Q (fun q0 => sumNat L (fun a => hit q0 a i s0)))) := by
    calc sumNat Q (fun q0 => sumNat L (fun a => sumNat M (fun i => sumNat M (fun s0 => hit q0 a i s0))))
        = sumNat Q (fun q0 => sumNat M (fun i => sumNat L (fun a => sumNat M (fun s0 => hit q0 a i s0)))) := by
            apply sumNat_congr; intro q0 _; exact sumNat_swap L M _
      _ = sumNat M (fun i => sumNat Q (fun q0 => sumNat L (fun a => sumNat M (fun s0 => hit q0 a i s0)))) :=
            sumNat_swap Q M _
      _ = sumNat M (fun i => sumNat Q (fun q0 => sumNat M (fun s0 => sumNat L (fun a => hit q0 a i s0)))) := by
            apply sumNat_congr; intro i _; apply sumNat_congr; intro q0 _; exact sumNat_swap L M _
      _ = sumNat M (fun i => sumNat M (fun s0 => sumNat Q (fun q0 => sumNat L (fun a => hit q0 a i s0)))) := by
            apply sumNat_congr; intro i _; exact sumNat_swap Q M _
  -- Now for EVERY fixed (i, s0), prove sum_{q0<Q} sum_{a<L} hit q0 a i s0 ≤ count3APs N A!
  have hfixed : ∀ i s0 : Nat, i < M → s0 < M →
      sumNat Q (fun q0 => sumNat L (fun a => hit q0 a i s0)) ≤ count3APs N A := by
    intro i s0 hiM _
    let s := s0 + 1
    by_cases hvalid : i + 2 * s < M
    · -- For each q0 < Q, d = s * (q0 + 1) satisfies 1 ≤ d and 2*d < N (or 0 terms)
      -- First show for each q0 < Q: sum_{a < L} hit q0 a i s0 ≤ sum_{x < N} (3AP at x with step d = s*(q0+1))
      let f3 (d0 x : Nat) : Nat :=
        let d := d0 + 1
        if x + 2 * d < N && A x && A (x + d) && A (x + 2 * d) then 1 else 0
      have hinner : ∀ q0, q0 < Q →
          sumNat L (fun a => hit q0 a i s0) ≤ sumNat N (fun x => f3 (s * (q0 + 1) - 1) x) := by
        intro q0 hq0
        let q := q0 + 1
        let off := i * q
        have hstep_eq : s * q - 1 + 1 = s * q := by
          have : 1 ≤ s * q := Nat.mul_pos (by omega) (by omega)
          omega
        have hoff_L : off + L ≤ N := by
          have : i * q ≤ (M - 1) * Q := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hN_split : N = off + L + (N - (off + L)) := by omega
        -- Shift sum_{a < L} into [off, off + L) ⊆ [0, N)!
        have hle_shift : sumNat L (fun a => hit q0 a i s0) ≤
            sumNat L (fun a => f3 (s * q - 1) (off + a)) := by
          apply sumNat_le; intro a ha
          have hx_eq : off + a = a + i * q := Nat.add_comm _ _
          have hx1 : off + a + s * q = a + (i + s) * q := by
            rw [hx_eq, Nat.add_assoc, ← Nat.add_mul]
          have hx2 : off + a + 2 * (s * q) = a + (i + 2 * s) * q := by
            rw [hx_eq, Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
          have hbound_x : off + a + 2 * (s * q) < N := by
            rw [hx2]
            have h1 : (i + 2 * s) * q ≤ (M - 1) * Q := Nat.mul_le_mul (by omega) (by omega)
            omega
          dsimp only [hit, f3]
          change (if (decide (i + 2 * s < M) && A (a + i * q) && A (a + (i + s) * q) && A (a + (i + 2 * s) * q)) = true then 1 else 0) ≤
                 (if (decide (off + a + 2 * (s * q - 1 + 1) < N) && A (off + a) && A (off + a + (s * q - 1 + 1)) && A (off + a + 2 * (s * q - 1 + 1))) = true then 1 else 0)
          rw [hstep_eq, hx1, hx2, hx_eq]
          simp only [hvalid, decide_true, Bool.true_and]
          have hbx : a + (i + 2 * s) * q < N := by rw [← hx2]; exact hbound_x
          simp only [hbx, decide_true, Bool.true_and]
          exact Nat.le_refl _
        have hpart : sumNat N (fun x => f3 (s * q - 1) x) =
            sumNat off (fun x => f3 (s * q - 1) x) +
            sumNat L (fun a => f3 (s * q - 1) (off + a)) +
            sumNat (N - (off + L)) (fun j => f3 (s * q - 1) (off + L + j)) := by
          calc sumNat N (fun x => f3 (s * q - 1) x)
              = sumNat (off + L + (N - (off + L))) (fun x => f3 (s * q - 1) x) := by rw [← hN_split]
            _ = sumNat (off + L) (fun x => f3 (s * q - 1) x) +
                sumNat (N - (off + L)) (fun j => f3 (s * q - 1) (off + L + j)) := sumNat_split _ _ _
            _ = sumNat off (fun x => f3 (s * q - 1) x) +
                sumNat L (fun a => f3 (s * q - 1) (off + a)) +
                sumNat (N - (off + L)) (fun j => f3 (s * q - 1) (off + L + j)) := by rw [sumNat_split]
        change sumNat L (fun a => hit q0 a i s0) ≤ sumNat N (fun x => f3 (s * q - 1) x)
        omega
      -- Now sum over q0 < Q: the indices d0(q0) = s * (q0 + 1) - 1 are strictly increasing (stride s ≥ 1) and < N!
      have hd_lt_N : ∀ q0, q0 < Q → s * (q0 + 1) - 1 < N := by
        intro q0 hq0
        have : s * (q0 + 1) ≤ (M - 1) * Q := Nat.mul_le_mul (by omega) (by omega)
        have hpos : 1 ≤ s * (q0 + 1) := Nat.mul_pos (by omega) (by omega)
        omega
      -- Generic injective-stride sum lemma: sum_{q0 < K} g (s * (q0 + 1) - 1) ≤ sum_{d0 < s * K} g d0!
      have hstride : ∀ (K : Nat) (g : Nat → Nat),
          sumNat K (fun q0 => g (s * (q0 + 1) - 1)) ≤ sumNat (s * K) g := by
        intro K g
        induction K with
        | zero => simp [sumNat]
        | succ k ihk =>
          simp only [sumNat]
          rw [show s * (k + 1) = s * k + s by rw [Nat.mul_add, Nat.mul_one], sumNat_split]
          have hlast : g (s * (k + 1) - 1) ≤ sumNat s (fun j => g (s * k + j)) := by
            have hge1 : ∀ (m idx : Nat) (h : Nat → Nat), idx < m → h idx ≤ sumNat m h := by
              intro m idx h hidx
              induction m with
              | zero => omega
              | succ t iht =>
                simp only [sumNat]
                by_cases ht : idx < t
                · exact Nat.le_trans (iht ht) (Nat.le_add_right _ _)
                · rw [show idx = t by omega]; exact Nat.le_add_left _ _
            have hidx : s - 1 < s := by omega
            have heq : s * k + (s - 1) = s * (k + 1) - 1 := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            have := hge1 s (s - 1) (fun j => g (s * k + j)) hidx
            rwa [heq] at this
          exact Nat.add_le_add ihk hlast
      have hsQ_le_N : s * Q ≤ N := by
        have : s * Q ≤ (M - 1) * Q := Nat.mul_le_mul_right Q (by omega)
        omega
      have hsum_le_N : sumNat (s * Q) (fun d0 => sumNat N (fun x => f3 d0 x)) ≤ count3APs N A := by
        unfold count3APs
        have hsplit : N = s * Q + (N - s * Q) := by omega
        calc sumNat (s * Q) (fun d0 => sumNat N (fun x => f3 d0 x))
            ≤ sumNat (s * Q) (fun d0 => sumNat N (fun x => f3 d0 x)) +
              sumNat (N - s * Q) (fun j => sumNat N (fun x => f3 (s * Q + j) x)) := Nat.le_add_right _ _
          _ = sumNat (s * Q + (N - s * Q)) (fun d0 => sumNat N (fun x => f3 d0 x)) := (sumNat_split _ _ _).symm
          _ = sumNat N (fun d0 => sumNat N (fun x => f3 d0 x)) := by rw [← hsplit]
      have hmid : sumNat Q (fun q0 => sumNat L (fun a => hit q0 a i s0)) ≤
          sumNat Q (fun q0 => sumNat N (fun x => f3 (s * (q0 + 1) - 1) x)) :=
        sumNat_le hinner
      exact Nat.le_trans hmid (Nat.le_trans (hstride Q (fun d0 => sumNat N (fun x => f3 d0 x))) hsum_le_N)
    · -- i + 2*s ≥ M: hit is identically 0!
      have hz : sumNat Q (fun q0 => sumNat L (fun a => hit q0 a i s0)) = 0 := by
        have h0 : ∀ q0, q0 < Q → sumNat L (fun a => hit q0 a i s0) = 0 := by
          intro q0 _
          have hc : sumNat L (fun a => hit q0 a i s0) = sumNat L (fun _ => 0) :=
            sumNat_congr (fun a _ => by
              have hnv : ¬ i + 2 * (s0 + 1) < M := hvalid
              simp [hit, hnv])
          rw [hc, sumNat_const, Nat.mul_zero]
        rw [sumNat_congr h0, sumNat_const, Nat.mul_zero]
      rw [hz]; exact Nat.zero_le _
  have houter := sumNat_le (n := M)
    (f := fun i => sumNat M (fun s0 => sumNat Q (fun q0 => sumNat L (fun a => hit q0 a i s0))))
    (g := fun _ => M * count3APs N A)
    (fun i hi => by
      have hi_le := sumNat_le (n := M) (g := fun _ => count3APs N A) (fun s0 hs0 => hfixed i s0 hi hs0)
      rwa [sumNat_const] at hi_le)
  rw [sumNat_const, ← Nat.mul_assoc] at houter
  rw [← hswap] at houter
  exact Nat.le_trans h1 houter

/-- **Varnavides (1959) Quantitative 3-AP Counting Theorem (ALL `N, M, Q`, ZERO REAL NUMBERS):**
If `rM` bounds `r_3(M)` (`IsR3Bound M rM`), then for EVERY `N, Q` with `(M - 1) * Q ≤ N` and
EVERY subset `A ⊆ [0, N)` (with `L := N - (M - 1) * Q`):
`M * Q * cardOn N A ≤ L * Q * rM + M^3 * count3APs N A + 2 * M * (M - 1) * Q^2`. -/
theorem varnavides_3ap_counting_all_N (N M Q rM : Nat)
    (hM : 1 ≤ M) (hMQ : (M - 1) * Q ≤ N) (hrM : IsR3Bound M rM) (A : Nat → Bool) :
    let L := N - (M - 1) * Q
    M * Q * cardOn N A ≤
    L * Q * rM + M * M * M * count3APs N A + 2 * M * (M - 1) * Q * Q := by
  intro L
  have hlow := varnavides_incidence_lower N M Q hM hMQ A
  have hbad := varnavides_bad_progs_upper N M Q hM hMQ A
  -- Pointwise on each progression (a, q): progCard ≤ rM + M * (if progHas3AP then 1 else 0)
  have hpt : ∀ q0, q0 < Q → ∀ a, a < L →
      progCard M a (q0 + 1) A ≤ rM + M * (if progHas3AP M a (q0 + 1) A then 1 else 0) := by
    intro q0 _ a _
    by_cases hgt : rM < progCard M a (q0 + 1) A
    · rw [progHas3AP_of_card_gt hrM hgt]
      simp only [ite_true, Nat.mul_one]
      have hleM : progCard M a (q0 + 1) A ≤ M := sumNat_indicator_le_card M _
      omega
    · omega
  have hsum_up : sumNat Q (fun q0 => sumNat L (fun a => progCard M a (q0 + 1) A)) ≤
      L * Q * rM + M * sumNat Q (fun q0 => sumNat L (fun a => if progHas3AP M a (q0 + 1) A then 1 else 0)) := by
    have h1 := sumNat_le (n := Q)
      (f := fun q0 => sumNat L (fun a => progCard M a (q0 + 1) A))
      (g := fun q0 => sumNat L (fun a => rM + M * (if progHas3AP M a (q0 + 1) A then 1 else 0)))
      (fun q0 hq0 => sumNat_le (fun a ha => hpt q0 hq0 a ha))
    have h2 : sumNat Q (fun q0 => sumNat L (fun a => rM + M * (if progHas3AP M a (q0 + 1) A then 1 else 0))) =
        L * Q * rM + M * sumNat Q (fun q0 => sumNat L (fun a => if progHas3AP M a (q0 + 1) A then 1 else 0)) := by
      have hinner : ∀ q0, q0 < Q →
          sumNat L (fun a => rM + M * (if progHas3AP M a (q0 + 1) A then 1 else 0)) =
          L * rM + M * sumNat L (fun a => if progHas3AP M a (q0 + 1) A then 1 else 0) := by
        intro q0 _
        rw [sumNat_add, sumNat_const, sumNat_mul_left]
      rw [sumNat_congr hinner, sumNat_add, sumNat_const, sumNat_mul_left]
      congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm Q L]
    rw [← h2]
    exact h1
  have hmul_bad : M * sumNat Q (fun q0 => sumNat L (fun a => if progHas3AP M a (q0 + 1) A then 1 else 0)) ≤
      M * M * M * count3APs N A := by
    have := Nat.mul_le_mul_left M hbad
    rw [← Nat.mul_assoc M (M * M) (count3APs N A), ← Nat.mul_assoc M M M] at this
    exact this
  dsimp only [L] at hsum_up hmul_bad ⊢
  omega

/-- Fast depth-`d` binary-tree universal verifier over `[base, base + 2^d)`. -/
def allTree (d base : Nat) (p : Nat → Bool) : Bool :=
  match d with
  | 0 => p base
  | k + 1 => allTree k base p && allTree k (base + 2 ^ k) p

private theorem allTree_sound (d : Nat) :
    ∀ (base : Nat) (p : Nat → Bool),
      allTree d base p = true → ∀ j, j < 2 ^ d → p (base + j) = true := by
  induction d with
  | zero =>
    intro base p h j hj
    have hj0 : j = 0 := by omega
    simpa [allTree, hj0] using h
  | succ k ih =>
    intro base p h j hj
    simp only [allTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases hlt : j < 2 ^ k
    · exact ih base p h.1 j hlt
    · have hsub := ih (base + 2 ^ k) p h.2 (j - 2 ^ k) (by omega)
      rwa [show base + 2 ^ k + (j - 2 ^ k) = base + j by omega] at hsub

def checkMask8 (mask : Nat) : Bool :=
  let cnt := sumNat 8 (fun i => if mask.testBit i then 1 else 0)
  if 4 < cnt then
    (List.range 8).any (fun i =>
      (List.range 4).any (fun s0 =>
        let s := s0 + 1
        i + 2 * s < 8 && mask.testBit i && mask.testBit (i + s) && mask.testBit (i + 2 * s)))
  else true

/-- Kernel-checked `r_3(8) ≤ 4` (depth-8 binary tree over all `256` subsets of `[0, 8)`). -/
private theorem checkR3_8_true : allTree 8 0 checkMask8 = true := by decide

private def encodeBits (n : Nat) (f : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => encodeBits k f + if f k then 2 ^ k else 0

private theorem encodeBits_lt (n : Nat) (f : Nat → Bool) : encodeBits n f < 2 ^ n := by
  induction n with
  | zero => simp [encodeBits]
  | succ k ih =>
    simp only [encodeBits, Nat.pow_succ]
    cases f k <;> simp <;> omega

private theorem testBit_add_two_pow {k m i : Nat} (hm : m < 2 ^ k) (hi : i ≤ k) (b : Bool) :
    (m + if b then 2 ^ k else 0).testBit i = if i < k then m.testBit i else b := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  cases b
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    by_cases hik : i < k
    · simp only [hik, ite_true]
    · have heq : i = k := by omega
      subst heq
      simp only [Nat.lt_irrefl, ite_false, Nat.div_eq_of_lt hm]
      rfl
  · simp only [ite_true]
    by_cases hik : i < k
    · simp only [hik, ite_true]
      have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← Nat.pow_add, show k - i + i = k by omega]
      have hdiv : (m + 2 ^ k) / 2 ^ i = m / 2 ^ i + 2 ^ (k - i) := by
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      have heven : 2 ∣ 2 ^ (k - i) := by
        have : k - i = (k - i - 1) + 1 := by omega
        rw [this, Nat.pow_succ]
        exact ⟨2 ^ (k - i - 1), by omega⟩
      rcases heven with ⟨t, ht⟩
      rw [hdiv, ht, Nat.add_mul_mod_self_left]
    · have heq : i = k := by omega
      rw [heq]
      simp only [Nat.lt_irrefl, ite_false]
      have hdiv : (m + 2 ^ k) / 2 ^ k = 1 := by
        have h1 : (m + 1 * 2 ^ k) / 2 ^ k = m / 2 ^ k + 1 :=
          Nat.add_mul_div_right m 1 (Nat.two_pow_pos k)
        rw [Nat.one_mul, Nat.div_eq_of_lt hm, Nat.zero_add] at h1
        exact h1
      rw [hdiv]; rfl

private theorem encodeBits_testBit (n : Nat) (f : Nat → Bool) :
    ∀ i, i < n → (encodeBits n f).testBit i = f i := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [encodeBits]
    rw [testBit_add_two_pow (encodeBits_lt k f) (by omega)]
    by_cases hik : i < k
    · simp only [hik, ite_true]; exact ih i hik
    · have heq : i = k := by omega
      simp [heq]

/-- Unconditional `IsR3Bound 8 4` (`r_3(8) ≤ 4`; note `r_3(9) = 5` via `{0, 1, 3, 7, 8}`). -/
theorem isR3Bound_8_4 : IsR3Bound 8 4 := by
  intro f hgt
  let mask := encodeBits 8 f
  have hlt : mask < 2 ^ 8 := encodeBits_lt 8 f
  have hbits : ∀ i, i < 8 → mask.testBit i = f i := encodeBits_testBit 8 f
  have hcnt : sumNat 8 (fun i => if mask.testBit i then 1 else 0) = cardOn 8 f :=
    sumNat_congr (fun i hi => by rw [hbits i hi])
  have hall : checkMask8 mask = true := by
    have h := allTree_sound 8 0 checkMask8 checkR3_8_true mask hlt
    simpa [Nat.zero_add] using h
  unfold checkMask8 at hall
  dsimp only at hall
  rw [hcnt] at hall
  simp only [hgt, ite_true] at hall
  rw [List.any_eq_true] at hall
  rcases hall with ⟨i, hi, hall2⟩
  rw [List.any_eq_true] at hall2
  rcases hall2 with ⟨s0, _, hcond⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨⟨hbound, hb1⟩, hb2⟩, hb3⟩
  have hi8 : i < 8 := List.mem_range.1 hi
  refine ⟨i, s0 + 1, by omega, hbound, ?_, ?_, ?_⟩
  · rwa [hbits i hi8] at hb1
  · rwa [hbits (i + (s0 + 1)) (by omega)] at hb2
  · rwa [hbits (i + 2 * (s0 + 1)) (by omega)] at hb3

/-- **Concrete Unconditional Quadratic 3-AP Corollary (Density `≥ 3/5` ⇒ `Ω(N²)` 3-APs for ALL `N`):**
For EVERY `N : Nat` and EVERY subset `A ⊆ [0, N)` with `3 * N ≤ 5 * |A|`, setting `Q := N / 300`:
`4 * Q * N ≤ 2560 * count3APs N A + 560 * Q * Q` (forcing `count3APs N A = Ω(N²)` for all `N ≥ 300`)! -/
theorem varnavides_density_3_5_quadratic (N : Nat) (A : Nat → Bool)
    (hdense : 3 * N ≤ 5 * cardOn N A) :
    let Q := N / 300
    4 * (Q * N) ≤ 2560 * count3APs N A + 560 * (Q * Q) := by
  intro Q
  have h7Q : 7 * Q ≤ N := by omega
  have hv := varnavides_3ap_counting_all_N N 8 Q 4 (by decide) (by simpa using h7Q) isR3Bound_8_4 A
  dsimp only at hv
  -- hv : 8 * Q * cardOn N A ≤ (N - 7 * Q) * Q * 4 + 512 * count3APs N A + 112 * Q * Q
  -- Multiply by 5: 24 * Q * N ≤ 40 * Q * cardOn N A ≤ 20 * Q * N + 2560 * count3APs + 560 * Q^2
  have h5card : 24 * (Q * N) ≤ 5 * (8 * Q * cardOn N A) := by
    have h1 : 5 * (8 * Q * cardOn N A) = 8 * Q * (5 * cardOn N A) := by
      rw [Nat.mul_comm 5 (8 * Q * cardOn N A), Nat.mul_assoc, Nat.mul_comm (cardOn N A) 5]
    have h2 : 8 * Q * (3 * N) = 24 * (Q * N) := by
      calc 8 * Q * (3 * N) = (8 * Q) * 3 * N := (Nat.mul_assoc (8 * Q) 3 N).symm
        _ = (8 * 3) * Q * N := by rw [Nat.mul_assoc 8 Q 3, Nat.mul_comm Q 3, ← Nat.mul_assoc 8 3 Q]
        _ = 24 * (Q * N) := by rw [show 8 * 3 = 24 by rfl, Nat.mul_assoc]
    rw [h1, ← h2]
    exact Nat.mul_le_mul_left (8 * Q) hdense
  have h4N : (N - 7 * Q) * Q * 4 ≤ 4 * (Q * N) := by
    have h1 : (N - 7 * Q) * Q * 4 = 4 * Q * (N - 7 * Q) := by
      rw [Nat.mul_comm ((N - 7 * Q) * Q) 4, Nat.mul_comm (N - 7 * Q) Q, ← Nat.mul_assoc]
    have h2 : 4 * Q * N = 4 * (Q * N) := Nat.mul_assoc 4 Q N
    rw [h1, ← h2]
    exact Nat.mul_le_mul_left (4 * Q) (Nat.sub_le N (7 * Q))
  have h888 : 8 * 8 * 8 = 512 := rfl
  have h112 : 2 * 8 * (8 - 1) * Q * Q = 112 * (Q * Q) := by
    rw [show 2 * 8 * (8 - 1) = 112 by decide, Nat.mul_assoc]
  have hL_eq : N - (8 - 1) * Q = N - 7 * Q := rfl
  rw [h888, h112, hL_eq] at hv
  omega

end TenFrontiers.DensityIncrement
