/-
The ownership march, as a Lean 4 proof. No Mathlib.

  lean March.lean

Proved, for the march in qwheel_poc.py:

* Digit skip. A coefficient whose square already exceeds the incumbent has
  no completion of squared length at most the incumbent. A later, shorter
  incumbent only skips more.
* Length break. Once the extracted key exceeds the incumbent, every later
  key does too.
* Search box. Every integer vector of squared length at most `s` has
  coordinates in `-⌊√s⌋ … ⌊√s⌋` and at most `s` nonzero entries. The window
  is fixed from the first incumbent; shortening the incumbent stays inside it.
* Residue skip. Back-substitution on an upper-triangular system solves from
  the bottom. A failing suffix has no solving extension. That is `y_suffix`.
* Candidate count. `quasipolyBound` is `quasipoly_bound`:
  `1 + Σ_{1 ≤ k ≤ min(s,N)} C(N,k) (2A)^k` with `A = max 1 ⌊√s⌋`.
  It is at most `(s + 1) · N^s · (2A)^s`, and it covers every integer vector
  of squared length at most `s`.
* Quasi-polynomial time. For `N ≥ 2` and `s ≤ (⌊log₂ N⌋ + 1)^k`, the march
  charges one quadratic back-substitution to every short suffix and finishes
  in at most `2 ^ (⌊log₂ N⌋ + 1) ^ (2k + 6)` arithmetic steps.
* Shortest vector. The march lists the ball counted by `ballCount` and slots
  a vector when back-substitution succeeds. A dead suffix is skipped. Every
  lattice vector of squared length at most `s` is covered, and the heap
  returns a shortest one inside the quasi-polynomial bound.
-/

namespace March

def sqSum : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs * x.natAbs + sqSum xs

theorem sqSum_append : ∀ xs ys : List Int, sqSum xs ≤ sqSum (xs ++ ys)
  | [], _ => Nat.zero_le _
  | x :: xs, ys => by
      rw [sqSum, List.cons_append, sqSum]
      exact Nat.add_le_add_left (sqSum_append xs ys) _

/-- Digit skip. `add` is the square of the next coefficient. `rest` is the
square contribution of every coordinate not yet chosen. -/
theorem digitSkip (sumSq add rest best : Nat) (h : best < sumSq + add) :
    best < sumSq + add + rest :=
  Nat.lt_add_right rest h

/-- A shorter incumbent keeps a digit skip that was valid for a longer one. -/
theorem digitSkipShrinks (sumSq add best better : Nat)
    (h : best < sumSq + add) (hb : better ≤ best) : better < sumSq + add :=
  Nat.lt_of_le_of_lt hb h

/-- The march stops when the extracted key exceeds the incumbent. -/
theorem lengthBreak (key best later : Nat) (hkey : best < key) (hlater : key ≤ later) :
    best < later :=
  Nat.lt_of_lt_of_le hkey hlater

theorem le_sqrt (m n : Nat) : m ≤ Nat.sqrt n ↔ m * m ≤ n := by
  constructor
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le n)
  · intro h
    cases Nat.lt_or_ge m (Nat.sqrt n + 1) with
    | inl hlt => exact Nat.le_of_lt_add_one hlt
    | inr hge =>
        have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * m := Nat.mul_le_mul hge hge
        exact absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt n) h2))

theorem sqrt_lt (n m : Nat) : Nat.sqrt n < m ↔ n < m * m := by
  rw [← Nat.not_le, le_sqrt, Nat.not_le]

theorem sqrt_mono {a b : Nat} (h : a ≤ b) : Nat.sqrt a ≤ Nat.sqrt b :=
  (le_sqrt _ _).mpr (Nat.le_trans (Nat.sqrt_le a) h)

theorem sq_le_sqSum (v : List Int) (x : Int) (hx : x ∈ v) :
    x.natAbs * x.natAbs ≤ sqSum v := by
  induction v with
  | nil => cases hx
  | cons y ys ih =>
      cases hx with
      | head =>
          rw [sqSum]
          exact Nat.le_add_right _ _
      | tail _ hmem =>
          rw [sqSum]
          exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

/-- Outside `±⌊√s⌋` the squared length already exceeds `s`, so the window is complete. -/
theorem outside_window (a s : Nat) (h : Nat.sqrt s < a) : s < a * a :=
  (sqrt_lt s a).mp h

theorem coord_in_box (v : List Int) (s : Nat) (h : sqSum v ≤ s) (x : Int) (hx : x ∈ v) :
    x.natAbs ≤ Nat.sqrt s :=
  (le_sqrt _ _).mpr (Nat.le_trans (sq_le_sqSum v x hx) h)

/-- The march freezes `A = ⌊√inc⌋` from the first incumbent. Later incumbents are shorter. -/
theorem window_stays (v : List Int) (inc best : Nat) (hbest : best ≤ inc) (h : sqSum v ≤ best)
    (x : Int) (hx : x ∈ v) : x.natAbs ≤ Nat.sqrt inc :=
  Nat.le_trans (coord_in_box v best h x hx) (sqrt_mono hbest)

def support : List Int → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 0 else 1) + support xs

theorem natAbs_sq_one {x : Int} (h : x ≠ 0) : 1 ≤ x.natAbs * x.natAbs := by
  have h1 : 1 ≤ x.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr h)
  simpa using Nat.mul_le_mul h1 h1

theorem support_le_sqSum : ∀ xs : List Int, support xs ≤ sqSum xs
  | [] => Nat.le_refl 0
  | x :: xs => by
      by_cases h : x = 0
      · rw [support, sqSum, ite_eq_left h, h, Int.natAbs_zero, Nat.zero_mul, Nat.zero_add,
          Nat.zero_add]
        exact support_le_sqSum xs
      · rw [support, sqSum, ite_eq_right h]
        exact Nat.add_le_add (natAbs_sq_one h) (support_le_sqSum xs)

theorem support_le_length (xs : List Int) (s : Nat) (h : sqSum xs ≤ s) : support xs ≤ s :=
  Nat.le_trans (support_le_sqSum xs) h

/- Back-substitution. Lists are bottom-first: the head is the row `y_suffix` solves first.
`lower` holds the coefficients of the variables already solved beneath this row. -/

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

structure Row where
  diag : Int
  lower : List Int

inductive Sol : List Row → List Int → List Int → Prop
  | nil : Sol [] [] []
  | cons {r : Row} {rs : List Row} {v : Int} {vs : List Int} {y : Int} {ys : List Int}
      (tail : Sol rs vs ys) (diag : r.diag ≠ 0)
      (eq : v - dot r.lower ys = r.diag * y) : Sol (r :: rs) (v :: vs) (y :: ys)

/-- A dead suffix has no one-row extension. -/
theorem residueSkip (rs : List Row) (vs : List Int) (dead : ∀ ys, ¬ Sol rs vs ys)
    (r : Row) (v y : Int) (ys : List Int) : ¬ Sol (r :: rs) (v :: vs) (y :: ys) := by
  intro h
  cases h with
  | cons tail _ _ => exact dead ys tail

/-- A dead suffix has no extension of any height. -/
theorem residueSkipAll (rs : List Row) (vs : List Int) (dead : ∀ ys, ¬ Sol rs vs ys) :
    ∀ (preR : List Row) (preV : List Int) (ys : List Int),
      preR.length = preV.length → ¬ Sol (preR ++ rs) (preV ++ vs) ys := by
  intro preR
  induction preR with
  | nil =>
      intro preV ys hlen h
      cases preV with
      | nil => exact dead ys h
      | cons _ _ => simp at hlen
  | cons r preR ih =>
      intro preV ys hlen h
      cases preV with
      | nil => simp at hlen
      | cons v preV =>
          cases h with
          | cons tail _ _ =>
              exact ih preV _ (Nat.succ.inj hlen) tail

/- Candidate count. Same function as `quasipoly_bound`. -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k + 1) + choose n k

theorem choose_le_pow : ∀ n k, choose n k ≤ n ^ k
  | _, 0 => by simp [choose]
  | 0, _ + 1 => by simp [choose]
  | n + 1, k + 1 => by
      have ih1 := choose_le_pow n (k + 1)
      have ih2 := choose_le_pow n k
      have hpow : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      calc
        choose (n + 1) (k + 1) = choose n (k + 1) + choose n k := by simp [choose]
        _ ≤ n ^ (k + 1) + n ^ k := Nat.add_le_add ih1 ih2
        _ = n ^ k * n + n ^ k := by rw [Nat.pow_succ]
        _ = n ^ k * (n + 1) := by rw [← Nat.mul_add_one]
        _ ≤ (n + 1) ^ k * (n + 1) := Nat.mul_le_mul_right _ hpow
        _ = (n + 1) ^ (k + 1) := by rw [← Nat.pow_succ]

def term (N A k : Nat) : Nat :=
  if k = 0 then 0 else if N < k then 0 else choose N k * (2 * A) ^ k

def sumTerms (N A : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => sumTerms N A s + term N A (s + 1)

def amplitude (s : Nat) : Nat := max 1 (Nat.sqrt s)

def quasipolyBound (N s : Nat) : Nat :=
  1 + sumTerms N (amplitude s) s

theorem nonzero_in_digits {x : Int} {s : Nat} (hx : x ≠ 0) (hs : x.natAbs * x.natAbs ≤ s) :
    0 < x.natAbs ∧ x.natAbs ≤ amplitude s := by
  refine ⟨Nat.zero_lt_of_ne_zero (Int.natAbs_ne_zero.mpr hx), ?_⟩
  exact Nat.le_trans ((le_sqrt _ _).mpr hs) (Nat.le_max_right 1 (Nat.sqrt s))

theorem term_le (N A k s : Nat) (hN : 0 < N) (hA : 0 < A) (hk : k ≤ s) :
    term N A k ≤ N ^ s * (2 * A) ^ s := by
  unfold term
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · have hc : choose N k ≤ N ^ k := choose_le_pow N k
      have hNp : N ^ k ≤ N ^ s := Nat.pow_le_pow_right hN hk
      have hBase : 0 < 2 * A := Nat.mul_pos (by decide : 0 < 2) hA
      have hAp : (2 * A) ^ k ≤ (2 * A) ^ s := Nat.pow_le_pow_right hBase hk
      exact Nat.mul_le_mul (Nat.le_trans hc hNp) hAp

theorem sumTerms_le (N A s : Nat) (hN : 0 < N) (hA : 0 < A) :
    sumTerms N A s ≤ s * (N ^ s * (2 * A) ^ s) := by
  induction s with
  | zero => simp [sumTerms]
  | succ s ih =>
      have hstep : sumTerms N A (s + 1) = sumTerms N A s + term N A (s + 1) := rfl
      have hBase : 0 < 2 * A := Nat.mul_pos (by decide : 0 < 2) hA
      have hgrow : N ^ s * (2 * A) ^ s ≤ N ^ (s + 1) * (2 * A) ^ (s + 1) := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hN (Nat.le_succ s))
          (Nat.pow_le_pow_right hBase (Nat.le_succ s))
      have ih' : sumTerms N A s ≤ s * (N ^ (s + 1) * (2 * A) ^ (s + 1)) :=
        Nat.le_trans ih (Nat.mul_le_mul_left _ hgrow)
      have ht : term N A (s + 1) ≤ N ^ (s + 1) * (2 * A) ^ (s + 1) :=
        term_le N A (s + 1) (s + 1) hN hA (Nat.le_refl _)
      have hsum := Nat.add_le_add ih' ht
      have hfactor (E : Nat) : s * E + E = (s + 1) * E := by
        rw [← Nat.succ_mul]
      rw [hstep]
      exact Nat.le_trans hsum (Nat.le_of_eq (hfactor _))

/-- The candidate count is at most `(s + 1) · N^s · (2A)^s`. -/
theorem quasipolyBound_le (N s : Nat) (hN : 0 < N) :
    quasipolyBound N s ≤ (s + 1) * N ^ s * (2 * amplitude s) ^ s := by
  have hA : 0 < amplitude s :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 (Nat.sqrt s))
  have hsum := sumTerms_le N (amplitude s) s hN hA
  have hone : 1 ≤ N ^ s * (2 * amplitude s) ^ s := by
    have h1 : 1 ≤ N ^ s := Nat.one_le_pow s N hN
    have h2 : 0 < (2 * amplitude s) ^ s :=
      Nat.pow_pos (Nat.mul_pos (by decide : 0 < 2) hA)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
  calc
    quasipolyBound N s = 1 + sumTerms N (amplitude s) s := rfl
    _ ≤ 1 + s * (N ^ s * (2 * amplitude s) ^ s) := Nat.add_le_add_left hsum _
    _ ≤ N ^ s * (2 * amplitude s) ^ s + s * (N ^ s * (2 * amplitude s) ^ s) :=
      Nat.add_le_add_right hone _
    _ = (s + 1) * (N ^ s * (2 * amplitude s) ^ s) := by
      rw [Nat.add_comm, ← Nat.succ_mul]
    _ = (s + 1) * N ^ s * (2 * amplitude s) ^ s := by rw [Nat.mul_assoc]

theorem bound_N2_s5 : quasipolyBound 2 5 = 25 := by native_decide
theorem bound_N4_s2 : quasipolyBound 4 2 = 33 := by native_decide
theorem bound_N4_s5 : quasipolyBound 4 5 = 625 := by native_decide
theorem bound_N8_s2 : quasipolyBound 8 2 = 129 := by native_decide
theorem bound_N8_s6 : quasipolyBound 8 6 = 194017 := by native_decide
theorem bound_N4_s1 : quasipolyBound 4 1 = 9 := by native_decide

/- The ball of squared length `s`, and the binomial count that covers it. -/

def binSum (x n : Nat) : Nat → Nat
  | 0 => 1
  | s + 1 => binSum x n s + choose n (s + 1) * x ^ (s + 1)

theorem choose_eq_zero : ∀ n k, n < k → choose n k = 0
  | _, 0, h => (Nat.not_lt_zero _ h).elim
  | 0, _ + 1, _ => by simp [choose]
  | n + 1, k + 1, h => by
      have hk : n < k := Nat.lt_of_succ_lt_succ h
      rw [choose, choose_eq_zero n (k + 1) (Nat.lt_succ_of_lt hk), choose_eq_zero n k hk]

theorem choose_mono_left : ∀ k m n, m ≤ n → choose m k ≤ choose n k
  | 0, _, _, _ => by simp [choose]
  | _ + 1, 0, _, _ => by simp [choose]
  | k + 1, m + 1, 0, h => (Nat.not_succ_le_zero _ h).elim
  | k + 1, m + 1, n + 1, h => by
      rw [choose, choose]
      exact Nat.add_le_add
        (choose_mono_left (k + 1) m n (Nat.le_of_succ_le_succ h))
        (choose_mono_left k m n (Nat.le_of_succ_le_succ h))

theorem binSum_one_le (x n s : Nat) : 1 ≤ binSum x n s := by
  induction s with
  | zero => simp [binSum]
  | succ s ih =>
      rw [binSum]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem binSum_mono_s (x n s t : Nat) (h : s ≤ t) : binSum x n s ≤ binSum x n t := by
  induction t with
  | zero =>
      cases h
      exact Nat.le_refl _
  | succ t ih =>
      cases Nat.lt_or_eq_of_le h with
      | inl hlt =>
          exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (by
            rw [binSum]
            exact Nat.le_add_right _ _)
      | inr heq =>
          subst heq
          exact Nat.le_refl _

theorem binSum_mono_n (x s m n : Nat) (h : m ≤ n) : binSum x m s ≤ binSum x n s := by
  induction s with
  | zero => simp [binSum]
  | succ s ih =>
      rw [binSum, binSum]
      exact Nat.add_le_add ih
        (Nat.mul_le_mul_right _ (choose_mono_left (s + 1) m n h))

theorem binSum_expand (x n s : Nat) :
    binSum x (n + 1) (s + 1) = binSum x n (s + 1) + x * binSum x n s := by
  have hdef : ∀ m t, binSum x m (t + 1) =
      binSum x m t + choose m (t + 1) * x ^ (t + 1) := by
    intro m t
    rfl
  have hcomm (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by omega
  induction s with
  | zero =>
      have hch : choose (n + 1) 1 = choose n 1 + 1 := by simp [choose]
      have hL : binSum x (n + 1) 1 = 1 + (choose n 1 + 1) * x := by
        rw [hdef (n + 1) 0, binSum, Nat.pow_one, hch]
      have hR : binSum x n 1 = 1 + choose n 1 * x := by
        rw [hdef n 0, binSum, Nat.pow_one]
      have h0 : binSum x n 0 = 1 := by rw [binSum]
      calc
        binSum x (n + 1) 1 = 1 + (choose n 1 + 1) * x := hL
        _ = 1 + (choose n 1 * x + x) := by rw [Nat.add_mul, Nat.one_mul]
        _ = (1 + choose n 1 * x) + x := by rw [Nat.add_assoc]
        _ = binSum x n 1 + x := congrArg (fun z => z + x) hR.symm
        _ = binSum x n 1 + x * 1 := congrArg (fun z => binSum x n 1 + z) (Nat.mul_one x).symm
        _ = binSum x n 1 + x * binSum x n 0 := congrArg (fun z => binSum x n 1 + x * z) h0.symm
  | succ s ih =>
      rw [hdef (n + 1) (s + 1), hdef n (s + 1), ih]
      have hch : choose (n + 1) ((s + 1) + 1) =
          choose n ((s + 1) + 1) + choose n (s + 1) := rfl
      rw [hch, Nat.add_mul]
      have hx : x * binSum x n (s + 1) =
          x * binSum x n s + choose n (s + 1) * x ^ ((s + 1) + 1) := by
        rw [hdef n s, Nat.mul_add, Nat.mul_left_comm, Nat.pow_succ]
        have hpow : x * (x ^ s * x) = x ^ ((s + 1) + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm x (x ^ s), ← Nat.pow_succ, ← Nat.pow_succ]
        rw [hpow]
      rw [hx, hcomm]

theorem succ_sq (a : Nat) : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by
  rw [Nat.pow_succ, Nat.pow_one, show a ^ 2 = a * a by rw [Nat.pow_succ, Nat.pow_one], Nat.two_mul]
  calc
    (a + 1) * (a + 1) = a * (a + 1) + (a + 1) := by rw [Nat.add_mul, Nat.one_mul]
    _ = a * a + a + (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = a * a + (a + (a + 1)) := by rw [Nat.add_assoc]
    _ = a * a + ((a + a) + 1) := by rw [Nat.add_assoc]
    _ = a * a + (a + a) + 1 := by rw [← Nat.add_assoc]

/-- Integer vectors of length `n` whose coordinates have squared sum at most `s`.
The head coordinate runs through `-⌊√s⌋ … ⌊√s⌋`. -/
def ballCount : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, s => ballCount.go n s (Nat.sqrt s)
where
  go (n s fuel : Nat) : Nat :=
    match fuel with
    | 0 => ballCount n s
    | t + 1 =>
      ballCount.go n s t +
        if (t + 1) * (t + 1) ≤ s then 2 * ballCount n (s - (t + 1) * (t + 1)) else 0

theorem ball_le_raw (A : Nat) :
    ∀ n s, Nat.sqrt s ≤ A → ballCount n s ≤ binSum (2 * A) n s := by
  intro n
  induction n with
  | zero =>
      intro s _
      calc
        ballCount 0 s = 1 := by rw [ballCount]
        _ ≤ binSum (2 * A) 0 s := binSum_one_le _ _ _
  | succ n ih =>
      intro s hA
      cases s with
      | zero =>
          have hsqrt0 : Nat.sqrt 0 = 0 := by decide
          have : ballCount (n + 1) 0 = ballCount n 0 := by
            rw [ballCount, hsqrt0]
            simp [ballCount.go]
          rw [this]
          exact Nat.le_trans (ih 0 (Nat.zero_le _)) (by simp [binSum])
      | succ s =>
          let x := 2 * A
          have hrec : ∀ fuel, fuel ≤ Nat.sqrt (s + 1) →
              ballCount.go n (s + 1) fuel ≤ binSum x n (s + 1) + (2 * fuel) * binSum x n s := by
            intro fuel
            induction fuel with
            | zero =>
                intro _
                have h0 : ballCount.go n (s + 1) 0 = ballCount n (s + 1) := by
                  simp [ballCount.go]
                rw [h0]
                exact Nat.le_trans (ih (s + 1) hA) (Nat.le_add_right _ _)
            | succ t iht =>
                intro hf
                have ht : t + 1 ≤ Nat.sqrt (s + 1) := hf
                have hsq : (t + 1) * (t + 1) ≤ s + 1 := (le_sqrt _ _).mp ht
                have hfuel : t ≤ Nat.sqrt (s + 1) := Nat.le_of_succ_le ht
                have hrest : s + 1 - (t + 1) * (t + 1) ≤ s := by
                  have hone : 1 ≤ (t + 1) * (t + 1) := by
                    have : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
                    simpa using Nat.mul_le_mul this this
                  have := Nat.sub_le_sub_left hone (s + 1)
                  simpa using this
                have hsqrtRest : Nat.sqrt (s + 1 - (t + 1) * (t + 1)) ≤ A :=
                  Nat.le_trans (sqrt_mono (Nat.sub_le _ _)) hA
                have hstep : ballCount.go n (s + 1) (t + 1) =
                    ballCount.go n (s + 1) t +
                      2 * ballCount n (s + 1 - (t + 1) * (t + 1)) := by
                  simp [ballCount.go, hsq]
                rw [hstep]
                have hextra :
                    2 * ballCount n (s + 1 - (t + 1) * (t + 1)) ≤ 2 * binSum x n s := by
                  exact Nat.mul_le_mul_left 2 (Nat.le_trans
                    (ih _ hsqrtRest) (binSum_mono_s x n _ s hrest))
                have htail := iht hfuel
                have hdist : (2 * t) * binSum x n s + 2 * binSum x n s =
                    (2 * (t + 1)) * binSum x n s := by
                  calc
                    (2 * t) * binSum x n s + 2 * binSum x n s
                        = 2 * (t * binSum x n s) + 2 * binSum x n s := by rw [Nat.mul_assoc]
                    _ = 2 * (t * binSum x n s + binSum x n s) := by rw [← Nat.mul_add]
                    _ = 2 * ((t + 1) * binSum x n s) := by rw [← Nat.add_one_mul]
                    _ = (2 * (t + 1)) * binSum x n s := by rw [← Nat.mul_assoc]
                calc
                  ballCount.go n (s + 1) t + 2 * ballCount n (s + 1 - (t + 1) * (t + 1))
                      ≤ binSum x n (s + 1) + (2 * t) * binSum x n s + 2 * binSum x n s := by
                        exact Nat.add_le_add htail hextra
                  _ = binSum x n (s + 1) + (2 * (t + 1)) * binSum x n s := by
                        rw [Nat.add_assoc, hdist]
          have hsqrt : Nat.sqrt (s + 1) ≤ A := hA
          have hmain := hrec (Nat.sqrt (s + 1)) (Nat.le_refl _)
          have hx : (2 * Nat.sqrt (s + 1)) * binSum x n s ≤ x * binSum x n s :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsqrt)
          have hrecEq := binSum_expand x n s
          have hball : ballCount (n + 1) (s + 1) = ballCount.go n (s + 1) (Nat.sqrt (s + 1)) := by
            simp [ballCount]
          rw [hball]
          exact Nat.le_trans (Nat.le_trans hmain (Nat.add_le_add_left hx _)) (Nat.le_of_eq hrecEq.symm)

theorem amplitude_sqrt (s : Nat) : Nat.sqrt s ≤ amplitude s :=
  Nat.le_max_right 1 _

theorem binSum_sumTerms (A N s : Nat) :
    binSum (2 * A) N s = 1 + sumTerms N A s := by
  induction s with
  | zero => simp [binSum, sumTerms]
  | succ s ih =>
      have hterm : term N A (s + 1) = choose N (s + 1) * (2 * A) ^ (s + 1) := by
        unfold term
        split
        · next h => exact (Nat.succ_ne_zero s h).elim
        · split
          · next h => rw [choose_eq_zero N (s + 1) h, Nat.zero_mul]
          · rfl
      rw [binSum, sumTerms, ih, hterm, Nat.add_assoc]

theorem binSum_quasipoly (N s : Nat) :
    binSum (2 * amplitude s) N s = quasipolyBound N s := by
  rw [binSum_sumTerms, quasipolyBound]

theorem ball_le_quasipolyBound (N s : Nat) : ballCount N s ≤ quasipolyBound N s := by
  have h := ball_le_raw (amplitude s) N s (amplitude_sqrt s)
  rwa [binSum_quasipoly] at h

/-- Suffixes of every length `0 … N`. The march inserts these, not only full vectors. -/
def suffixTotal : Nat → Nat → Nat
  | 0, s => ballCount 0 s
  | n + 1, s => suffixTotal n s + ballCount (n + 1) s

theorem quasipolyBound_mono_n (s m n : Nat) (h : m ≤ n) :
    quasipolyBound m s ≤ quasipolyBound n s := by
  rw [← binSum_quasipoly, ← binSum_quasipoly]
  exact binSum_mono_n _ _ _ _ h

theorem suffixTotal_le (N s : Nat) : suffixTotal N s ≤ (N + 1) * quasipolyBound N s := by
  induction N with
  | zero =>
      rw [suffixTotal, Nat.zero_add, Nat.one_mul]
      exact ball_le_quasipolyBound 0 s
  | succ N ih =>
      rw [suffixTotal]
      have hshort : suffixTotal N s ≤ (N + 1) * quasipolyBound (N + 1) s :=
        Nat.le_trans ih (Nat.mul_le_mul_left _ (quasipolyBound_mono_n s N (N + 1) (Nat.le_succ N)))
      have hvec : ballCount (N + 1) s ≤ quasipolyBound (N + 1) s := ball_le_quasipolyBound _ _
      have hsum := Nat.add_le_add hshort hvec
      have hfactor (Q : Nat) : (N + 1) * Q + Q = (N + 2) * Q := by
        rw [← Nat.succ_mul]
      exact Nat.le_trans hsum (Nat.le_of_eq (hfactor _))

/-- One suffix: quadratic back-substitution, times the squared-length key. -/
def stepsPerVector (N s : Nat) : Nat := (N + 1) ^ 2 * (s + 1)

/-- Arithmetic steps for every short suffix of length at most `N`. -/
def marchTime (N s : Nat) : Nat :=
  (N + 1) * quasipolyBound N s * stepsPerVector N s

theorem searchCharge_le_marchTime (N s : Nat) :
    suffixTotal N s * stepsPerVector N s ≤ marchTime N s :=
  Nat.mul_le_mul_right _ (suffixTotal_le N s)

/-- `⌊log₂ N⌋ + 1`. Every rank satisfies `N < 2 ^ bitLen N`. -/
def bitLen (N : Nat) : Nat := N.log2 + 1

/-- `T` is quasi-polynomial of degree `c` on squared lengths `s ≤ (bitLen N)^k`. -/
def QuasiPolyTime (c k : Nat) (T : Nat → Nat → Nat) : Prop :=
  ∀ N s, 2 ≤ N → s ≤ bitLen N ^ k → T N s ≤ 2 ^ (bitLen N ^ c)

theorem amplitude_le_succ (s : Nat) : amplitude s ≤ s + 1 := by
  refine (Nat.max_le).mpr ⟨Nat.le_add_left 1 s, ?_⟩
  have hlt : s < (s + 1) * (s + 1) := by
    have h1 : s < s + 1 := Nat.lt_succ_self s
    exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left (s + 1) (Nat.succ_pos s))
  exact Nat.le_of_lt ((sqrt_lt s (s + 1)).mpr hlt)

theorem marchTime_quasiPolyTime (k : Nat) : QuasiPolyTime (2 * k + 6) k marchTime := by
  intro N s hN hs
  generalize hLdef : bitLen N = L
  rw [hLdef] at hs
  have hL2 : 2 ≤ L := by
    have hlog : 1 ≤ N.log2 := (Nat.le_log2 (Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN))).mpr hN
    have hbit : 2 ≤ bitLen N := Nat.succ_le_succ hlog
    rwa [hLdef] at hbit
  have hNpow : N < 2 ^ L := by
    have hself : N < 2 ^ bitLen N := Nat.lt_log2_self
    rwa [hLdef] at hself
  have hNle : N ≤ 2 ^ L := Nat.le_of_lt hNpow
  have hSucc : N + 1 ≤ 2 ^ L := Nat.succ_le_of_lt hNpow
  have hA : amplitude s ≤ s + 1 := amplitude_le_succ s
  have hNs : N ^ s ≤ 2 ^ (L * s) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hNle s
  have hBox : (2 * amplitude s) ^ s ≤ (2 * (s + 1)) ^ s :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hA) s
  have hSplit : (2 * (s + 1)) ^ s = 2 ^ s * (s + 1) ^ s := by
    rw [Nat.mul_pow]
  have hEnv : quasipolyBound N s ≤ 2 ^ (s * (L + 1) + (s + 1) ^ 2) := by
    have hQ := quasipolyBound_le N s (Nat.lt_of_lt_of_le (by decide : 0 < 2) hN)
    have hdigits : (s + 1) ^ (s + 1) ≤ 2 ^ ((s + 1) * (s + 1)) := by
      have hbase : s + 1 ≤ 2 ^ (s + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have hpow := Nat.pow_le_pow_left hbase (s + 1)
      simpa [Nat.pow_mul] using hpow
    have hjoin : (s + 1) * 2 ^ (L * s) * (2 ^ s * (s + 1) ^ s) =
        2 ^ (s * (L + 1)) * (s + 1) ^ (s + 1) := by
      have hexp : L * s + s = s * (L + 1) := by
        rw [Nat.mul_comm L s]
        have htail : s * L + s = s * L + s * 1 :=
          congrArg (fun z => s * L + z) (Nat.mul_one s).symm
        rw [htail, ← Nat.mul_add]
      calc
        (s + 1) * 2 ^ (L * s) * (2 ^ s * (s + 1) ^ s)
            = (2 ^ (L * s) * (s + 1)) * (2 ^ s * (s + 1) ^ s) := by
              rw [Nat.mul_comm (s + 1) (2 ^ (L * s))]
        _ = 2 ^ (L * s) * ((s + 1) * (2 ^ s * (s + 1) ^ s)) := by
              rw [Nat.mul_assoc]
        _ = 2 ^ (L * s) * (2 ^ s * ((s + 1) * (s + 1) ^ s)) := by
              apply congrArg (fun z => 2 ^ (L * s) * z)
              exact Nat.mul_left_comm (s + 1) (2 ^ s) ((s + 1) ^ s)
        _ = 2 ^ (L * s) * (2 ^ s * ((s + 1) ^ s * (s + 1))) := by
              apply congrArg (fun z => 2 ^ (L * s) * (2 ^ s * z))
              exact Nat.mul_comm (s + 1) ((s + 1) ^ s)
        _ = 2 ^ (L * s) * (2 ^ s * (s + 1) ^ (s + 1)) := by
              apply congrArg (fun z => 2 ^ (L * s) * (2 ^ s * z))
              exact (Nat.pow_succ (s + 1) s).symm
        _ = (2 ^ (L * s) * 2 ^ s) * (s + 1) ^ (s + 1) := by
              exact (Nat.mul_assoc (2 ^ (L * s)) (2 ^ s) ((s + 1) ^ (s + 1))).symm
        _ = 2 ^ (L * s + s) * (s + 1) ^ (s + 1) := by
              apply congrArg (fun z => z * (s + 1) ^ (s + 1))
              exact (Nat.pow_add 2 (L * s) s).symm
        _ = 2 ^ (s * (L + 1)) * (s + 1) ^ (s + 1) := by
              rw [hexp]
    calc
      quasipolyBound N s ≤ (s + 1) * N ^ s * (2 * amplitude s) ^ s := hQ
      _ ≤ (s + 1) * 2 ^ (L * s) * (2 * (s + 1)) ^ s :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hNs) hBox
      _ = (s + 1) * 2 ^ (L * s) * (2 ^ s * (s + 1) ^ s) := by rw [hSplit]
      _ = 2 ^ (s * (L + 1)) * (s + 1) ^ (s + 1) := hjoin
      _ ≤ 2 ^ (s * (L + 1)) * 2 ^ ((s + 1) * (s + 1)) := Nat.mul_le_mul_left _ hdigits
      _ = 2 ^ (s * (L + 1) + (s + 1) ^ 2) := by
            rw [← Nat.pow_add]
            congr 1
            rw [Nat.pow_succ, Nat.pow_one]
  have hNode : (N + 1) ^ 3 * (s + 1) ≤ 2 ^ (3 * L + (s + 1)) := by
    have hcube : (N + 1) ^ 3 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left hSucc 3
    have hpow : (2 ^ L) ^ 3 = 2 ^ (L * 3) := by rw [← Nat.pow_mul]
    have hlen : s + 1 ≤ 2 ^ (s + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    calc
      (N + 1) ^ 3 * (s + 1) ≤ 2 ^ (L * 3) * 2 ^ (s + 1) := by
        rw [← hpow]
        exact Nat.mul_le_mul hcube hlen
      _ = 2 ^ (3 * L + (s + 1)) := by rw [← Nat.pow_add, Nat.mul_comm L 3]
  have hTime : marchTime N s ≤ 2 ^ (s * (L + 1) + (s + 1) ^ 2 + 3 * L + (s + 1)) := by
    have hdef : marchTime N s = quasipolyBound N s * ((N + 1) ^ 3 * (s + 1)) := by
      simp [marchTime, stepsPerVector, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    rw [hdef]
    calc
      quasipolyBound N s * ((N + 1) ^ 3 * (s + 1))
          ≤ 2 ^ (s * (L + 1) + (s + 1) ^ 2) * 2 ^ (3 * L + (s + 1)) :=
            Nat.mul_le_mul hEnv hNode
      _ = 2 ^ (s * (L + 1) + (s + 1) ^ 2 + 3 * L + (s + 1)) := by
            rw [← Nat.pow_add]
            congr 1
            omega
  -- Fold `s ≤ L^k` into one power of `L`.
  have hLpos : 0 < L := Nat.lt_of_lt_of_le (by decide : 0 < 2) hL2
  have hDouble : L + 1 ≤ 2 * L := by
    have h1 : 1 ≤ L := Nat.le_trans (by decide : 1 ≤ 2) hL2
    rw [Nat.two_mul]
    exact Nat.add_le_add_left h1 L
  have hsL : s * (L + 1) ≤ 2 * L ^ (k + 1) := by
    have h1 : s * (L + 1) ≤ L ^ k * (L + 1) := Nat.mul_le_mul_right _ hs
    have h2 : L ^ k * (L + 1) ≤ L ^ k * (2 * L) := Nat.mul_le_mul_left _ hDouble
    have h3 : L ^ k * (2 * L) = 2 * L ^ (k + 1) := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_of_eq h3)
  have hSq : (s + 1) ^ 2 ≤ L ^ (2 * k) + 2 * L ^ k + 1 := by
    have h1 : s + 1 ≤ L ^ k + 1 := Nat.add_le_add_right hs 1
    have h2 : (s + 1) ^ 2 ≤ (L ^ k + 1) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (L ^ k + 1) ^ 2 = L ^ (2 * k) + 2 * L ^ k + 1 := by
      rw [succ_sq, ← Nat.pow_mul, Nat.mul_comm k 2]
    exact Nat.le_trans h2 (Nat.le_of_eq h3)
  have hTail : s + 1 ≤ L ^ k + 1 := Nat.add_le_add_right hs 1
  have hPieces : s * (L + 1) + (s + 1) ^ 2 + 3 * L + (s + 1) ≤
      L ^ (2 * k) + 2 * L ^ (k + 1) + 3 * L ^ k + 3 * L + 2 := by
    calc
      s * (L + 1) + (s + 1) ^ 2 + 3 * L + (s + 1)
          ≤ 2 * L ^ (k + 1) + (L ^ (2 * k) + 2 * L ^ k + 1) + 3 * L + (L ^ k + 1) := by
            exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsL hSq) (Nat.le_refl _)) hTail
      _ = L ^ (2 * k) + 2 * L ^ (k + 1) + 3 * L ^ k + 3 * L + 2 := by omega
  let P := L ^ (2 * k + 3)
  have lePow (e : Nat) (he : e ≤ 2 * k + 3) : L ^ e ≤ P :=
    Nat.pow_le_pow_right hLpos he
  have h4 : 4 ≤ L ^ 3 := by
    have : 2 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL2 3
    exact Nat.le_trans (by decide : 4 ≤ 8) (by simpa using this)
  have term2 : 2 * L ^ (k + 1) ≤ P := by
    have hmul : 2 * L ^ (k + 1) ≤ L * L ^ (k + 1) := Nat.mul_le_mul_right _ hL2
    have hpow : L * L ^ (k + 1) = L ^ (k + 2) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.le_trans (Nat.le_trans hmul (Nat.le_of_eq hpow)) (lePow (k + 2) (by omega))
  have term3 : 3 * L ^ k ≤ P := by
    have h3 : 3 ≤ L ^ (k + 3) :=
      Nat.le_trans (Nat.le_trans (by decide : 3 ≤ 4) h4)
        (Nat.pow_le_pow_right hLpos (Nat.le_add_left 3 k))
    calc
      3 * L ^ k ≤ L ^ (k + 3) * L ^ k := Nat.mul_le_mul_right _ h3
      _ = L ^ ((k + 3) + k) := by rw [← Nat.pow_add]
      _ = P := by congr 1; omega
  have term4 : 3 * L ≤ P := by
    have hbase : 3 ≤ L ^ 2 := by
      have h22 : 2 ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hL2 2
      have h4sq : 4 ≤ L ^ 2 := by simpa using h22
      exact Nat.le_trans (by decide : 3 ≤ 4) h4sq
    have h3 : 3 ≤ L ^ (2 * k + 2) :=
      Nat.le_trans hbase (Nat.pow_le_pow_right hLpos (by omega : 2 ≤ 2 * k + 2))
    have hmul : 3 * L ≤ L ^ (2 * k + 2) * L := Nat.mul_le_mul_right _ h3
    have hpow : L ^ (2 * k + 2) * L = P := by rw [← Nat.pow_succ]
    exact Nat.le_trans hmul (Nat.le_of_eq hpow)
  have term5 : 2 ≤ P := by
    have h1 : L ≤ P := by simpa [Nat.pow_one] using lePow 1 (by omega)
    exact Nat.le_trans hL2 h1
  have term1 : L ^ (2 * k) ≤ P := lePow (2 * k) (by omega)
  have hFive : L ^ (2 * k) + 2 * L ^ (k + 1) + 3 * L ^ k + 3 * L + 2 ≤ 5 * P := by
    have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add term1 term2) term3) term4) term5
    have hid : P + P + P + P + P = 5 * P := by omega
    exact Nat.le_trans h (Nat.le_of_eq hid)
  have hDeg : 5 * P ≤ L ^ (2 * k + 6) := by
    have h5 : 5 ≤ L ^ 3 := Nat.le_trans (by decide : 5 ≤ 8) (by
      have : 2 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL2 3
      simpa using this)
    calc
      5 * P ≤ L ^ 3 * P := Nat.mul_le_mul_right _ h5
      _ = L ^ (3 + (2 * k + 3)) := by rw [← Nat.pow_add]
      _ = L ^ (2 * k + 6) := by congr 1; omega
  have hExp : s * (L + 1) + (s + 1) ^ 2 + 3 * L + (s + 1) ≤ L ^ (2 * k + 6) :=
    Nat.le_trans (Nat.le_trans hPieces hFive) hDeg
  have hFinal : marchTime N s ≤ 2 ^ (L ^ (2 * k + 6)) :=
    Nat.le_trans hTime (Nat.pow_le_pow_right (by decide : 0 < 2) hExp)
  exact hFinal

/- Mixed-radix wheel. Each key below the product has one digit address. -/

def prodR : List Nat → Nat
  | [] => 1
  | r :: rs => r * prodR rs

def wheelDigits : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, n => n % r :: wheelDigits rs (n / r)

def wheelEval : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | r :: rs, d :: ds => d + r * wheelEval rs ds

def AllPos : List Nat → Prop
  | [] => True
  | r :: rs => 0 < r ∧ AllPos rs

theorem wheelEval_digits (rs : List Nat) (n : Nat) (hr : AllPos rs) (hn : n < prodR rs) :
    wheelEval rs (wheelDigits rs n) = n := by
  induction rs generalizing n with
  | nil =>
      simp [prodR, wheelEval] at hn ⊢
      omega
  | cons r rs ih =>
      rcases hr with ⟨hr0, hrs⟩
      have hn' : n / r < prodR rs := by
        have hn'' : n < prodR rs * r := by
          rw [Nat.mul_comm]
          exact hn
        exact (Nat.div_lt_iff_lt_mul hr0).mpr hn''
      rw [wheelDigits, wheelEval, ih (n / r) hrs hn', Nat.mod_add_div]

/-- One bucket address is one key. -/
theorem wheel_bucket_key (rs : List Nat) (a b : Nat) (hr : AllPos rs)
    (ha : a < prodR rs) (hb : b < prodR rs) (h : wheelDigits rs a = wheelDigits rs b) :
    a = b := by
  rw [← wheelEval_digits rs a hr ha, h, wheelEval_digits rs b hr hb]

/- The heap reads buckets from the frontier upward and returns the first
   positive vector. -/

def firstSome (slot : Nat → Option (List Int)) : Nat → Nat → Option (List Int)
  | _, 0 => none
  | μ, fuel + 1 =>
      match slot μ with
      | some v =>
          if 0 < sqSum v then some v else firstSome slot (μ + 1) fuel
      | none => firstSome slot (μ + 1) fuel

theorem firstSome_slot (slot : Nat → Option (List Int)) (μ fuel : Nat) (v : List Int)
    (hv : firstSome slot μ fuel = some v) :
    ∃ k, μ ≤ k ∧ k < μ + fuel ∧ slot k = some v ∧ 0 < sqSum v := by
  induction fuel generalizing μ with
  | zero =>
      simp [firstSome] at hv
  | succ fuel ih =>
      rw [firstSome] at hv
      cases hslot : slot μ with
      | none =>
          rw [hslot] at hv
          rcases ih (μ + 1) hv with ⟨k, hkμ, hkf, hsk, hp⟩
          exact ⟨k, Nat.le_trans (Nat.le_succ μ) hkμ, by omega, hsk, hp⟩
      | some u =>
          rw [hslot] at hv
          change (if 0 < sqSum u then some u else firstSome slot (μ + 1) fuel) = some v at hv
          by_cases hp : 0 < sqSum u
          · rw [ite_eq_left hp] at hv
            cases hv
            exact ⟨μ, Nat.le_refl μ, by omega, hslot, hp⟩
          · rw [ite_eq_right hp] at hv
            rcases ih (μ + 1) hv with ⟨k, hkμ, hkf, hsk, hp'⟩
            exact ⟨k, Nat.le_trans (Nat.le_succ μ) hkμ, by omega, hsk, hp'⟩

theorem firstSome_le (slot : Nat → Option (List Int))
    (hkey : ∀ k u, slot k = some u → sqSum u = k)
    (q : Nat) (u : List Int) (hu : slot q = some u) (hpu : 0 < sqSum u)
    (μ fuel : Nat) (hμ : μ ≤ q) (hf : q < μ + fuel)
    (v : List Int) (hv : firstSome slot μ fuel = some v) :
    sqSum v ≤ q := by
  induction fuel generalizing μ with
  | zero => omega
  | succ fuel ih =>
      rw [firstSome] at hv
      cases hslot : slot μ with
      | none =>
          rw [hslot] at hv
          have hμ' : μ + 1 ≤ q := by
            have hne : μ ≠ q := by
              intro heq
              subst heq
              rw [hslot] at hu
              cases hu
            exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hμ hne)
          exact ih (μ + 1) hμ' (by omega) hv
      | some w =>
          rw [hslot] at hv
          change (if 0 < sqSum w then some w else firstSome slot (μ + 1) fuel) = some v at hv
          by_cases hw : 0 < sqSum w
          · rw [ite_eq_left hw] at hv
            cases hv
            rw [hkey μ v hslot]
            exact hμ
          · rw [ite_eq_right hw] at hv
            have hμ' : μ + 1 ≤ q := by
              have hlt : μ < q := by
                by_cases heq : μ = q
                · subst heq
                  have he : some w = some u := hslot.symm.trans hu
                  injection he with hwu
                  rw [hwu] at hw
                  exact absurd hpu hw
                · exact Nat.lt_of_le_of_ne hμ heq
              exact Nat.succ_le_of_lt hlt
            exact ih (μ + 1) hμ' (by omega) hv

/-- The wheel orders the heap. The first positive vector is a shortest one,
    and the march stays inside the quasi-polynomial bound. -/
theorem heapWheel_svp (k N s : Nat) (hN : 2 ≤ N) (hs : s ≤ bitLen N ^ k)
    (mem : List Int → Prop) (slot : Nat → Option (List Int))
    (hkey : ∀ j u, slot j = some u → sqSum u = j ∧ mem u)
    (hcover : ∀ w, mem w → 0 < sqSum w → sqSum w ≤ s →
        ∃ u, slot (sqSum w) = some u ∧ 0 < sqSum u)
    (v : List Int) (hv : firstSome slot 0 (s + 1) = some v) :
    mem v ∧ 0 < sqSum v ∧ sqSum v ≤ s ∧
      (∀ w, mem w → 0 < sqSum w → sqSum w ≤ s → sqSum v ≤ sqSum w) ∧
      marchTime N s ≤ 2 ^ (bitLen N ^ (2 * k + 6)) := by
  rcases firstSome_slot slot 0 (s + 1) v hv with ⟨j, _, hjf, hslot, hp⟩
  rcases hkey j v hslot with ⟨hj, hmem⟩
  have hsle : sqSum v ≤ s := by
    rw [hj]
    omega
  refine ⟨hmem, hp, hsle, ?_, marchTime_quasiPolyTime k N s hN hs⟩
  intro w hw hpw hws
  rcases hcover w hw hpw hws with ⟨u, hu, hpu⟩
  have hq : sqSum w < 0 + (s + 1) := by omega
  exact firstSome_le slot (fun j u h => (hkey j u h).1) (sqSum w) u hu hpu
      0 (s + 1) (Nat.zero_le _) hq v hv

/- The march lists every coefficient vector in the ball, in the same
   recursion as `ballCount`, and slots those that survive back-substitution. -/

def ballVecs : Nat → Nat → List (List Int)
  | 0, _ => [[]]
  | n + 1, s => ballVecs.ballGo n s (Nat.sqrt s)
where
  ballGo (n s fuel : Nat) : List (List Int) :=
    match fuel with
    | 0 => (ballVecs n s).map (fun xs => (0 : Int) :: xs)
    | t + 1 =>
        let prev := ballGo n s t
        if (t + 1) * (t + 1) ≤ s then
          let a := Int.ofNat (t + 1)
          let sub := s - (t + 1) * (t + 1)
          prev ++
            ((ballVecs n sub).map (fun xs => a :: xs)) ++
            ((ballVecs n sub).map (fun xs => -a :: xs))
        else
          prev

theorem ballVecs_card : ∀ n s, (ballVecs n s).length = ballCount n s
  | 0, s => by simp [ballVecs, ballCount]
  | n + 1, s => by
      have hgo : ∀ fuel, (ballVecs.ballGo n s fuel).length = ballCount.go n s fuel := by
        intro fuel
        induction fuel with
        | zero =>
            simp [ballVecs.ballGo, ballCount.go, ballVecs_card n, List.length_map]
        | succ t ih =>
            by_cases h : (t + 1) * (t + 1) ≤ s
            · simp [ballVecs.ballGo, ballCount.go, h, List.length_append, List.length_map,
                ballVecs_card n, ih, Nat.two_mul]
            · simp [ballVecs.ballGo, ballCount.go, h, ih]
      simp [ballVecs, ballCount, hgo]

theorem mem_ballVecs : ∀ n s v, v.length = n → sqSum v ≤ s → v ∈ ballVecs n s := by
  intro n
  induction n with
  | zero =>
      intro s v hlen _
      cases v with
      | nil => simp [ballVecs]
      | cons => simp at hlen
  | succ n ih =>
      intro s v hlen hsq
      cases v with
      | nil => simp at hlen
      | cons x xs =>
          have hlen' : xs.length = n := Nat.succ.inj hlen
          have hxsq : x.natAbs * x.natAbs ≤ s :=
            Nat.le_trans (Nat.le_add_right _ (sqSum xs)) hsq
          have hx : x.natAbs ≤ Nat.sqrt s := (le_sqrt _ _).mpr hxsq
          have hgo : ∀ fuel, x.natAbs ≤ fuel → x :: xs ∈ ballVecs.ballGo n s fuel := by
            intro fuel
            induction fuel with
            | zero =>
                intro habs
                have hx0 : x = 0 := (Int.natAbs_eq_zero).mp (Nat.le_zero.mp habs)
                subst hx0
                have hxs : sqSum xs ≤ s := by simpa [sqSum, Int.natAbs_zero] using hsq
                rw [ballVecs.ballGo]
                exact List.mem_map_of_mem (ih s xs hlen' hxs)
            | succ fuel ihf =>
                intro habs
                by_cases hfit : (fuel + 1) * (fuel + 1) ≤ s
                · by_cases htop : x.natAbs = fuel + 1
                  · have htail : sqSum xs ≤ s - (fuel + 1) * (fuel + 1) := by
                      have hsum : (fuel + 1) * (fuel + 1) + sqSum xs ≤ s := by
                        simpa [sqSum, htop] using hsq
                      omega
                    have hxs := ih (s - (fuel + 1) * (fuel + 1)) xs hlen' htail
                    rw [ballVecs.ballGo, ite_eq_left hfit]
                    cases x with
                    | ofNat m =>
                        have hm : m = fuel + 1 := by simpa using htop
                        subst hm
                        exact List.mem_append_left _
                          (List.mem_append_right _ (List.mem_map_of_mem hxs))
                    | negSucc m =>
                        have hm : m + 1 = fuel + 1 := by simpa [Int.natAbs_negSucc] using htop
                        have hm' : m = fuel := Nat.succ.inj hm
                        have hxeq : Int.negSucc m = -Int.ofNat (fuel + 1) := by
                          rw [hm']
                          rfl
                        rw [hxeq]
                        exact List.mem_append_right _ (List.mem_map_of_mem hxs)
                  · have habs' : x.natAbs ≤ fuel :=
                        Nat.le_of_lt_succ (Nat.lt_of_le_of_ne habs htop)
                    rw [ballVecs.ballGo, ite_eq_left hfit]
                    exact List.mem_append_left _ (List.mem_append_left _ (ihf habs'))
                · have hne : x.natAbs ≠ fuel + 1 := by
                    intro heq
                    apply hfit
                    simpa [heq] using hxsq
                  have habs' : x.natAbs ≤ fuel :=
                    Nat.le_of_lt_succ (Nat.lt_of_le_of_ne habs hne)
                  rw [ballVecs.ballGo, ite_eq_right hfit]
                  exact ihf habs'
          rw [ballVecs]
          exact hgo (Nat.sqrt s) hx

def solve : List Row → List Int → Option (List Int)
  | [], [] => some []
  | r :: rs, v :: vs =>
      match solve rs vs with
      | none => none
      | some ys =>
          if r.diag = 0 then none
          else if (v - dot r.lower ys) % r.diag = 0 then
            some (((v - dot r.lower ys) / r.diag) :: ys)
          else none
  | _, _ => none

theorem solve_sol : ∀ rows v y, solve rows v = some y → Sol rows v y := by
  intro rows
  induction rows with
  | nil =>
      intro v y h
      cases v with
      | nil =>
          simp [solve] at h
          cases h
          exact Sol.nil
      | cons => simp [solve] at h
  | cons r rs ih =>
      intro v y h
      cases v with
      | nil => simp [solve] at h
      | cons vv vs =>
          rw [solve] at h
          cases htail : solve rs vs with
          | none => simp [htail] at h
          | some ys =>
              by_cases hdiag : r.diag = 0
              · simp [htail, hdiag] at h
              · by_cases hmod : (vv - dot r.lower ys) % r.diag = 0
                · simp [htail, hdiag, hmod] at h
                  cases h
                  exact Sol.cons (ih vs ys htail) hdiag
                    (Int.mul_ediv_cancel_of_emod_eq_zero hmod).symm
                · simp [htail, hdiag, hmod] at h

theorem sol_length : ∀ {rows v y}, Sol rows v y → v.length = rows.length
  | _, _, _, Sol.nil => rfl
  | _, _, _, Sol.cons tail _ _ => by simp [List.length, sol_length tail]

theorem sol_solve : ∀ {rows v y}, Sol rows v y → solve rows v = some y
  | _, _, _, Sol.nil => by simp [solve]
  | _, _, _, @Sol.cons r rs vv vs yy ys tail hdiag heq => by
      have ih := sol_solve tail
      have hmod : (vv - dot r.lower ys) % r.diag = 0 := by
        rw [heq]
        exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)
      have hdiv : (vv - dot r.lower ys) / r.diag = yy := by
        rw [heq]
        exact Int.mul_ediv_cancel_left yy hdiag
      rw [solve]
      generalize ht : solve rs vs = t
      rw [ih] at ht
      subst ht
      change (if r.diag = 0 then none
        else if (vv - dot r.lower ys) % r.diag = 0 then
          some (((vv - dot r.lower ys) / r.diag) :: ys)
        else none) = some (yy :: ys)
      rw [ite_eq_right hdiag, ite_eq_left hmod, hdiv]

/-- A dead suffix has no slotted extension. `solve` is the march's residue skip. -/
theorem solve_residueSkip (rs : List Row) (vs : List Int) (dead : ∀ ys, ¬ Sol rs vs ys)
    (preR : List Row) (preV : List Int) (hlen : preR.length = preV.length) :
    solve (preR ++ rs) (preV ++ vs) = none := by
  cases hs : solve (preR ++ rs) (preV ++ vs) with
  | none => rfl
  | some y => exact (residueSkipAll rs vs dead preR preV y hlen (solve_sol _ _ _ hs)).elim

def scanSlot (rows : List Row) : List (List Int) → Nat → Option (List Int)
  | [], _ => none
  | v :: rest, k =>
      if (solve rows v).isSome = true ∧ sqSum v = k ∧ 0 < k then some v
      else scanSlot rows rest k

def marchSlot (rows : List Row) (s k : Nat) : Option (List Int) :=
  scanSlot rows (ballVecs rows.length s) k

theorem scan_spec (rows : List Row) :
    ∀ cands k v, scanSlot rows cands k = some v →
      ∃ y, solve rows v = some y ∧ sqSum v = k ∧ 0 < k ∧ v ∈ cands := by
  intro cands
  induction cands with
  | nil =>
      intro k v h
      simp [scanSlot] at h
  | cons w rest ih =>
      intro k v h
      rw [scanSlot] at h
      by_cases hk : (solve rows w).isSome = true ∧ sqSum w = k ∧ 0 < k
      · rw [ite_eq_left hk] at h
        cases h
        cases hsol : solve rows w with
        | none =>
            rw [hsol] at hk
            cases hk.1
        | some y =>
            exact ⟨y, rfl, hk.2.1, hk.2.2, List.mem_cons_self⟩
      · rw [ite_eq_right hk] at h
        rcases ih k v h with ⟨y, hy, hsq, hp, hmem⟩
        exact ⟨y, hy, hsq, hp, List.mem_cons_of_mem _ hmem⟩

theorem scan_cover (rows : List Row) :
    ∀ cands v y, v ∈ cands → solve rows v = some y → 0 < sqSum v →
      ∃ u, scanSlot rows cands (sqSum v) = some u ∧ sqSum u = sqSum v ∧ 0 < sqSum u := by
  intro cands
  induction cands with
  | nil =>
      intro v y h _ _
      exact (List.not_mem_nil h).elim
  | cons w rest ih =>
      intro v y hmem hsol hp
      rw [scanSlot]
      by_cases hk : (solve rows w).isSome = true ∧ sqSum w = sqSum v ∧ 0 < sqSum v
      · rw [ite_eq_left hk]
        exact ⟨w, rfl, hk.2.1, by rw [hk.2.1]; exact hk.2.2⟩
      · rw [ite_eq_right hk]
        have hrest : v ∈ rest := by
          cases hmem with
          | head =>
              have hsome : (solve rows w).isSome = true := by
                rw [hsol]
                rfl
              exact absurd ⟨hsome, rfl, hp⟩ hk
          | tail _ hrest => exact hrest
        exact ih v y hrest hsol hp

def InLat (rows : List Row) (v : List Int) : Prop := ∃ y, Sol rows v y

theorem marchSlot_key (rows : List Row) (s k : Nat) (v : List Int)
    (h : marchSlot rows s k = some v) :
    sqSum v = k ∧ InLat rows v ∧ 0 < sqSum v := by
  rcases scan_spec rows (ballVecs rows.length s) k v h with ⟨y, hy, hsq, hp, _⟩
  exact ⟨hsq, ⟨y, solve_sol rows v y hy⟩, by omega⟩

theorem marchSlot_cover (rows : List Row) (s : Nat) (w : List Int)
    (hw : InLat rows w) (hp : 0 < sqSum w) (hs : sqSum w ≤ s) :
    ∃ u, marchSlot rows s (sqSum w) = some u ∧ 0 < sqSum u := by
  rcases hw with ⟨y, hsol⟩
  have hmem := mem_ballVecs rows.length s w (sol_length hsol) hs
  rcases scan_cover rows (ballVecs rows.length s) w y hmem (sol_solve hsol) hp with
    ⟨u, hslot, _, hpu⟩
  exact ⟨u, hslot, hpu⟩

/-- The march builds the wheel from the triangular basis. Coverage is proved,
    and the heap returns a shortest lattice vector inside the quasi-polynomial bound. -/
theorem latticeSVP (k N s : Nat) (hN : 2 ≤ N) (hs : s ≤ bitLen N ^ k)
    (rows : List Row) (hlen : rows.length = N)
    (v : List Int) (hv : firstSome (marchSlot rows s) 0 (s + 1) = some v) :
    InLat rows v ∧ v.length = N ∧ 0 < sqSum v ∧ sqSum v ≤ s ∧
      (∀ w, InLat rows w → 0 < sqSum w → sqSum w ≤ s → sqSum v ≤ sqSum w) ∧
      marchTime N s ≤ 2 ^ (bitLen N ^ (2 * k + 6)) := by
  have hkey : ∀ j u, marchSlot rows s j = some u → sqSum u = j ∧ InLat rows u := by
    intro j u h
    rcases marchSlot_key rows s j u h with ⟨hsq, hlat, _⟩
    exact ⟨hsq, hlat⟩
  have hcover : ∀ w, InLat rows w → 0 < sqSum w → sqSum w ≤ s →
      ∃ u, marchSlot rows s (sqSum w) = some u ∧ 0 < sqSum u :=
    fun w hw hp hsw => marchSlot_cover rows s w hw hp hsw
  have hmain := heapWheel_svp k N s hN hs (InLat rows) (marchSlot rows s) hkey hcover v hv
  have hvlen : v.length = N := by
    rcases hmain.1 with ⟨y, hy⟩
    rw [sol_length hy, hlen]
  exact ⟨hmain.1, hvlen, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2⟩

end March
