import March

/-
Module-LWE on Z[x]/(x^n+1), read by the march.

A sample `t = B s + e - q k` is the lattice vector `(-e, s, 1)` on an
upper-triangular basis whose diagonal is `q` on the error rows and `1` on
the secret and homogenizing rows. `moduleLWE_svp` is `latticeSVP` for that
vector: the heap returns a shortest positive lattice vector of squared
length at most `S`, inside the same quasi-polynomial bound, whenever
`‖e‖² + ‖s‖² + 1 ≤ S ≤ (⌊log₂ D⌋ + 1)^k`.

`moduleLWE_readout_one` names that vector: it equals `(-e, s, 1)` or its
negative when `‖e‖² + ‖s‖² + 1 < 4` and every nonzero lattice vector ending
in `0` has squared length greater than `4(‖e‖² + ‖s‖²) + 1`.
`moduleLWE_readout` is the same identification with the homogenizing
coordinate scaled to a positive integer `M`, the vector `(-e, s, M)`, and
the bound `‖e‖² + ‖s‖² + M² < 4 M²`. `moduleLWE_readout_scaled` takes
`M = ‖e‖² + ‖s‖² + 1` and proves that bound.

The ML-KEM-512 left list, half-width `h = N/2`, alphabet 7 and error
alphabet 5, modulus 3329, is `7^h * 5^λ` for the least `λ` with
`3329^λ ≥ 5^λ * 7^h`. The density
`log₂ 7 * log₂ 3329 / (2 * (log₂ 3329 - log₂ 5))` lies in
`[1.75115, 1.75125)`, so it equals 1.7512 to four decimal places.
-/

namespace March

def scaleDen : Nat := 12000

theorem kem512_log7_lo : 2 ^ 33688 ≤ 7 ^ scaleDen := by native_decide
theorem kem512_log7_hi : 7 ^ scaleDen < 2 ^ 33689 := by native_decide
theorem kem512_log5_lo : 2 ^ 27863 ≤ 5 ^ scaleDen := by native_decide
theorem kem512_log5_hi : 5 ^ scaleDen < 2 ^ 27864 := by native_decide
theorem kem512_log3329_lo : 2 ^ 140410 ≤ 3329 ^ scaleDen := by native_decide
theorem kem512_log3329_hi : 3329 ^ scaleDen < 2 ^ 140411 := by native_decide

/-- Lower corner of the density, written `175115/100000 = 1.75115`. -/
theorem kem512_scale_lo :
    175115 * (2 * scaleDen * (140410 + 1 - 27863)) ≤ 100000 * 33688 * (140410 + 1) := by
  native_decide

/-- Upper corner of the density, written `175125/100000 = 1.75125`. -/
theorem kem512_scale_hi :
    100000 * (33688 + 1) * 140410 < 175125 * (2 * scaleDen * (140410 - 27863 - 1)) := by
  native_decide

def lamGo (h lam fuel : Nat) : Nat :=
  match fuel with
  | 0 => lam
  | fuel + 1 =>
    if 5 ^ lam * 7 ^ h ≤ 3329 ^ lam then lam
    else lamGo h (lam + 1) fuel

/-- Least `λ` with `3329^λ ≥ 5^λ * 7^h`. -/
def kem512Lam (h : Nat) : Nat := lamGo h 0 h

/-- Left-list cardinality for `N = 2h` secret coefficients. -/
def kem512List (h : Nat) : Nat := 7 ^ h * 5 ^ kem512Lam h

theorem kem512_balance_base (h : Nat) : 5 ^ h * 7 ^ h ≤ 3329 ^ h := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide : 5 * 7 ≤ 3329) h

theorem lamGo_spec (h lam fuel : Nat)
    (hex : 5 ^ (lam + fuel) * 7 ^ h ≤ 3329 ^ (lam + fuel))
    (hprev : ∀ j, j < lam → ¬ (5 ^ j * 7 ^ h ≤ 3329 ^ j)) :
    5 ^ lamGo h lam fuel * 7 ^ h ≤ 3329 ^ lamGo h lam fuel ∧
      lam ≤ lamGo h lam fuel ∧
      ∀ j, j < lamGo h lam fuel → ¬ (5 ^ j * 7 ^ h ≤ 3329 ^ j) := by
  induction fuel generalizing lam with
  | zero =>
      rw [lamGo]
      exact ⟨hex, Nat.le_refl _, hprev⟩
  | succ fuel ih =>
      rw [lamGo]
      by_cases hle : 5 ^ lam * 7 ^ h ≤ 3329 ^ lam
      · rw [ite_eq_left hle]
        exact ⟨hle, Nat.le_refl _, hprev⟩
      · rw [ite_eq_right hle]
        have hex' : 5 ^ (lam + 1 + fuel) * 7 ^ h ≤ 3329 ^ (lam + 1 + fuel) := by
          have heq : lam + 1 + fuel = lam + (fuel + 1) := by omega
          simpa [heq] using hex
        have hprev' : ∀ j, j < lam + 1 → ¬ (5 ^ j * 7 ^ h ≤ 3329 ^ j) := by
          intro j hj
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
          | inl hlt => exact hprev j hlt
          | inr heq =>
              subst heq
              exact hle
        rcases ih (lam + 1) hex' hprev' with ⟨hok, hleOut, hmin⟩
        exact ⟨hok, Nat.le_trans (Nat.le_succ _) hleOut, hmin⟩

theorem kem512Lam_spec (h : Nat) :
    5 ^ kem512Lam h * 7 ^ h ≤ 3329 ^ kem512Lam h ∧
      ∀ j, j < kem512Lam h → ¬ (5 ^ j * 7 ^ h ≤ 3329 ^ j) := by
  have hex : 5 ^ (0 + h) * 7 ^ h ≤ 3329 ^ (0 + h) := by
    simpa [Nat.zero_add] using kem512_balance_base h
  have hprev : ∀ j, j < 0 → ¬ (5 ^ j * 7 ^ h ≤ 3329 ^ j) := by
    intro j hj
    omega
  rcases lamGo_spec h 0 h hex hprev with ⟨hok, _, hmin⟩
  exact ⟨hok, hmin⟩

def negList (xs : List Int) : List Int := xs.map fun x => -x

theorem sqSum_append_eq : ∀ xs ys : List Int, sqSum (xs ++ ys) = sqSum xs + sqSum ys
  | [], ys => by simp [sqSum, List.nil_append]
  | x :: xs, ys => by
      rw [List.cons_append, sqSum, sqSum, sqSum_append_eq xs ys, Nat.add_assoc]

theorem sqSum_negList : ∀ xs : List Int, sqSum (negList xs) = sqSum xs
  | [] => rfl
  | x :: xs => by
      show (-x).natAbs * (-x).natAbs + sqSum (negList xs) =
        x.natAbs * x.natAbs + sqSum xs
      rw [sqSum_negList xs, Int.natAbs_neg]

theorem sqSum_one : sqSum [1] = 1 := by
  simp [sqSum]

def homRow : Row := { diag := 1, lower := [] }

def secretBlock : List Int → List Row
  | [] => []
  | _ :: xs =>
      { diag := 1, lower := List.replicate (xs.length + 1) 0 } :: secretBlock xs

def errorBlock (q : Int) : List (List Int) → List Int → List Row
  | [], _ => []
  | _, [] => []
  | b :: B, tv :: t =>
      { diag := q, lower := List.replicate B.length 0 ++ (b ++ [-tv]) }
        :: errorBlock q B t

def mlweRows (q : Int) (B : List (List Int)) (t s : List Int) : List Row :=
  errorBlock q B t ++ secretBlock s ++ [homRow]

def mlweVec (e s : List Int) : List Int := negList e ++ s ++ [1]

def mlweY (k s : List Int) : List Int := negList k ++ s ++ [1]

/-- `dot b s - t = q * k - e`, one error coordinate. -/
def AllBal (q : Int) (B : List (List Int)) (s t e k : List Int) : Prop :=
  match B, t, e, k with
  | [], [], [], [] => True
  | b :: B, tv :: t, ev :: e, kv :: k =>
      dot b s - tv = q * kv - ev ∧ AllBal q B s t e k
  | _, _, _, _ => False

theorem dot_rep_zero : ∀ n ys, dot (List.replicate n (0 : Int)) ys = 0
  | 0, _ => by simp [List.replicate, dot]
  | n + 1, [] => by simp [List.replicate, dot]
  | n + 1, y :: ys => by
      rw [List.replicate_succ, dot, Int.zero_mul, Int.zero_add]
      exact dot_rep_zero n ys

theorem dot_append (xs ys as bs : List Int) (h : xs.length = as.length) :
    dot (xs ++ ys) (as ++ bs) = dot xs as + dot ys bs := by
  induction xs generalizing as with
  | nil =>
      cases as with
      | nil => simp [dot, List.nil_append]
      | cons => simp at h
  | cons x xs ih =>
      cases as with
      | nil => simp at h
      | cons a as =>
          have hlen : xs.length = as.length := Nat.succ.inj h
          simp [List.cons_append, dot]
          rw [ih as hlen]
          rw [← Int.add_assoc]

theorem sol_hom : Sol [homRow] [1] [1] := by
  apply Sol.cons Sol.nil
  · decide
  · simp [homRow, dot, Int.sub_zero]

theorem sol_secret_hom : ∀ s : List Int,
    Sol (secretBlock s ++ [homRow]) (s ++ [1]) (s ++ [1])
  | [] => sol_hom
  | x :: xs => by
      rw [secretBlock, List.cons_append]
      refine Sol.cons (sol_secret_hom xs) ?_ ?_
      · change (1 : Int) ≠ 0
        decide
      · rw [dot_rep_zero, Int.sub_zero, Int.one_mul]

theorem negList_length (xs : List Int) : (negList xs).length = xs.length := by
  simp [negList]

theorem allBal_klen (q : Int) (s : List Int) :
    ∀ B t e k, AllBal q B s t e k → k.length = B.length := by
  intro B
  induction B with
  | nil =>
      intro t e k h
      cases t with
      | nil =>
          cases e with
          | nil =>
              cases k with
              | nil => rfl
              | cons => simp [AllBal] at h
          | cons => simp [AllBal] at h
      | cons => simp [AllBal] at h
  | cons b B ih =>
      intro t e k h
      cases t with
      | nil => simp [AllBal] at h
      | cons tv t =>
          cases e with
          | nil => simp [AllBal] at h
          | cons ev e =>
              cases k with
              | nil => simp [AllBal] at h
              | cons kv k =>
                  rcases h with ⟨_, hrest⟩
                  simp [ih t e k hrest]

theorem sol_mlwe (q : Int) (hq : q ≠ 0) (B : List (List Int)) (t s e k : List Int)
    (hbal : AllBal q B s t e k)
    (hlen : ∀ b, b ∈ B → b.length = s.length) :
    Sol (mlweRows q B t s) (mlweVec e s) (mlweY k s) := by
  induction B generalizing t e k with
  | nil =>
      cases t with
      | nil =>
          cases e with
          | nil =>
              cases k with
              | nil =>
                  simp [mlweRows, errorBlock, mlweVec, mlweY, negList]
                  exact sol_secret_hom s
              | cons => simp [AllBal] at hbal
          | cons => simp [AllBal] at hbal
      | cons => simp [AllBal] at hbal
  | cons b B ih =>
      cases t with
      | nil => simp [AllBal] at hbal
      | cons tv t =>
          cases e with
          | nil => simp [AllBal] at hbal
          | cons ev e =>
              cases k with
              | nil => simp [AllBal] at hbal
              | cons kv k =>
                  rcases hbal with ⟨hrow, hrest⟩
                  have hb : b.length = s.length := hlen b List.mem_cons_self
                  have hlen' : ∀ c, c ∈ B → c.length = s.length :=
                    fun c hc => hlen c (List.mem_cons_of_mem b hc)
                  have ihSol := ih t e k hrest hlen'
                  have hklen : k.length = B.length := allBal_klen q s B t e k hrest
                  have hlenz :
                      (List.replicate B.length (0 : Int)).length = (negList k).length := by
                    simp [List.length_replicate, negList_length, hklen]
                  have hdot :
                      dot (List.replicate B.length 0 ++ (b ++ [-tv])) (mlweY k s) =
                        dot b s - tv := by
                    rw [mlweY, List.append_assoc, dot_append _ _ _ _ hlenz, dot_rep_zero,
                      Int.zero_add, dot_append _ _ _ _ hb]
                    simp [dot, Int.mul_one, Int.sub_eq_add_neg]
                  have hrows :
                      mlweRows q (b :: B) (tv :: t) s =
                        { diag := q, lower := List.replicate B.length 0 ++ (b ++ [-tv]) }
                          :: mlweRows q B t s := by
                    simp [mlweRows, errorBlock, List.cons_append, List.append_assoc]
                  have hvec : mlweVec (ev :: e) s = -ev :: mlweVec e s := by
                    simp [mlweVec, negList, List.map_cons, List.cons_append]
                  have hy : mlweY (kv :: k) s = -kv :: mlweY k s := by
                    simp [mlweY, negList, List.map_cons, List.cons_append]
                  rw [hrows, hvec, hy]
                  apply Sol.cons ihSol hq
                  rw [hdot, hrow]
                  calc
                    -ev - (q * kv - ev) = -ev + -(q * kv - ev) := by rw [Int.sub_eq_add_neg]
                    _ = -ev + (ev - q * kv) := by rw [Int.neg_sub]
                    _ = -ev + (ev + -(q * kv)) := by rw [Int.sub_eq_add_neg]
                    _ = (-ev + ev) + -(q * kv) := by rw [← Int.add_assoc]
                    _ = 0 + -(q * kv) := by rw [Int.add_left_neg]
                    _ = -(q * kv) := by rw [Int.zero_add]
                    _ = q * -kv := by rw [Int.neg_mul_eq_mul_neg]

theorem mlwe_sqSum (e s : List Int) :
    sqSum (mlweVec e s) = sqSum e + sqSum s + 1 := by
  rw [mlweVec, sqSum_append_eq, sqSum_append_eq, sqSum_negList, sqSum_one, Nat.add_assoc]

theorem mlwe_sqSum_pos (e s : List Int) : 0 < sqSum (mlweVec e s) := by
  rw [mlwe_sqSum]
  omega

/-- The march's shortest vector is at most the Module-LWE secret. -/
theorem moduleLWE_svp (k S : Nat) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e kvec : List Int)
    (hbal : AllBal q B s t e kvec)
    (hlen : ∀ b, b ∈ B → b.length = s.length)
    (hD : 2 ≤ (mlweRows q B t s).length)
    (hS : S ≤ bitLen (mlweRows q B t s).length ^ k)
    (hsq : sqSum e + sqSum s + 1 ≤ S)
    (v : List Int)
    (hv : firstSome (marchSlot (mlweRows q B t s) S) 0 (S + 1) = some v) :
    InLat (mlweRows q B t s) v ∧ 0 < sqSum v ∧
      sqSum v ≤ sqSum e + sqSum s + 1 ∧
      marchTime (mlweRows q B t s).length S ≤
        2 ^ (bitLen (mlweRows q B t s).length ^ (2 * k + 6)) := by
  have hsol := sol_mlwe q hq B t s e kvec hbal hlen
  have hlat : InLat (mlweRows q B t s) (mlweVec e s) := ⟨mlweY kvec s, hsol⟩
  have hmain :=
    latticeSVP k (mlweRows q B t s).length S hD hS (mlweRows q B t s) rfl v hv
  have hle := hmain.2.2.2.2.1 (mlweVec e s) hlat (mlwe_sqSum_pos e s) (by
    rw [mlwe_sqSum]
    exact hsq)
  exact ⟨hmain.1, hmain.2.2.1,
    Nat.le_trans hle (by rw [mlwe_sqSum]; exact Nat.le_refl _), hmain.2.2.2.2.2⟩

def coeff (a : List Int) (i : Nat) : Int := a.getD i 0

def sumRange (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n

/-- Coefficient `t` of a product in `Z[x]/(x^n+1)`. -/
def negCoeff (n : Nat) (a b : List Int) (t : Nat) : Int :=
  sumRange n fun i =>
    if i ≤ t then coeff a i * coeff b (t - i)
    else -(coeff a i * coeff b (t + n - i))

theorem sumRange_zero : ∀ n f, (∀ i, i < n → f i = 0) → sumRange n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      rw [sumRange, sumRange_zero n f (fun i hi => hf i (Nat.lt_succ_of_lt hi)),
        hf n (Nat.lt_succ_self n), Int.add_zero]

theorem sumRange_only (n i : Nat) (f : Nat → Int) (hi : i < n)
    (hf : ∀ j, j < n → j ≠ i → f j = 0) : sumRange n f = f i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [sumRange]
      by_cases hlast : i = n
      · subst hlast
        rw [sumRange_zero i f (fun j hj => hf j (Nat.lt_succ_of_lt hj) (Nat.ne_of_lt hj)),
          Int.zero_add]
      · have hi' : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hlast
        rw [ih i hi' (fun j hj hne => hf j (Nat.lt_succ_of_lt hj) hne),
          hf n (Nat.lt_succ_self n) (Ne.symm hlast), Int.add_zero]

/-- A secret monomial `x^pos` contributes one shifted coefficient of `a`,
with a sign when the product wraps past `x^n + 1`. -/
theorem negCoeff_monomial (n pos t : Nat) (a b : List Int)
    (hpos : pos < n) (ht : t < n)
    (hb : ∀ j, coeff b j = if j = pos then 1 else 0) :
    negCoeff n a b t =
      if pos ≤ t then coeff a (t - pos) else -(coeff a (t + n - pos)) := by
  let i := if pos ≤ t then t - pos else t + n - pos
  have hi : i < n := by
    by_cases hpt : pos ≤ t
    · have : i = t - pos := by simp [i, hpt]
      omega
    · have : i = t + n - pos := by simp [i, hpt]
      omega
  have hf : ∀ j, j < n → j ≠ i →
      (if j ≤ t then coeff a j * coeff b (t - j) else -(coeff a j * coeff b (t + n - j))) = 0 := by
    intro j hj hne
    by_cases hjt : j ≤ t
    · have hidx : t - j ≠ pos := by
        intro heq
        apply hne
        have : i = t - pos := by
          have hposle : pos ≤ t := by omega
          simp [i, hposle]
        omega
      simp [hjt, hb (t - j), hidx, Int.mul_zero]
    · have hidx : t + n - j ≠ pos := by
        intro heq
        apply hne
        have hgt : ¬ pos ≤ t := by
          intro hle
          have : i = t - pos := by simp [i, hle]
          omega
        have : i = t + n - pos := by simp [i, hgt]
        omega
      simp [hjt, hb (t + n - j), hidx, Int.mul_zero, Int.neg_zero]
  have hsum := sumRange_only n i (fun j =>
    if j ≤ t then coeff a j * coeff b (t - j) else -(coeff a j * coeff b (t + n - j))) hi hf
  rw [negCoeff, hsum]
  by_cases hpt : pos ≤ t
  · have hi' : i = t - pos := by simp [i, hpt]
    have hle : t - pos ≤ t := by omega
    rw [hi', ite_eq_left hle, Nat.sub_sub_self hpt, hb pos, ite_eq_left rfl, Int.mul_one,
      ite_eq_left hpt]
  · have hi' : i = t + n - pos := by simp [i, hpt]
    have hgt : ¬ t + n - pos ≤ t := by omega
    have hposle : pos ≤ t + n := by omega
    rw [hi', ite_eq_right hgt, Nat.sub_sub_self hposle, hb pos, ite_eq_left rfl, Int.mul_one,
      ite_eq_right hpt]

def homRowOf (M : Nat) : Row := { diag := (M : Int), lower := [] }

def mlweRowsM (M : Nat) (q : Int) (B : List (List Int)) (t s : List Int) : List Row :=
  errorBlock q B t ++ secretBlock s ++ [homRowOf M]

def mlweVecM (M : Nat) (e s : List Int) : List Int := negList e ++ s ++ [(M : Int)]

def endsWith (v : List Int) (z : Int) : Prop := ∃ front, v = front ++ [z]

theorem int_add_pairs (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + b + c + d := by rw [← Int.add_assoc (a + b) c d]
    _ = a + (b + c) + d := by rw [← Int.add_assoc a b c]
    _ = a + (c + b) + d := by rw [Int.add_comm b c]
    _ = a + c + b + d := by rw [← Int.add_assoc a c b]
    _ = (a + c) + (b + d) := by rw [Int.add_assoc]

theorem nat_add_pairs (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc
    (a + b) + (c + d) = a + b + c + d := by rw [← Nat.add_assoc (a + b) c d]
    _ = a + (b + c) + d := by rw [← Nat.add_assoc a b c]
    _ = a + (c + b) + d := by rw [Nat.add_comm b c]
    _ = a + c + b + d := by rw [← Nat.add_assoc a c b]
    _ = (a + c) + (b + d) := by rw [Nat.add_assoc]

theorem expand_sq (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  calc
    (a + b) * (a + b) = (a + b) * a + (a + b) * b := by rw [Nat.mul_add]
    _ = (a * a + b * a) + (a * b + b * b) := by rw [Nat.add_mul, Nat.add_mul]
    _ = a * a + b * a + a * b + b * b := by rw [← Nat.add_assoc (a * a + b * a) (a * b) (b * b)]
    _ = a * a + a * b + a * b + b * b := by rw [Nat.mul_comm b a]
    _ = a * a + (a * b + a * b) + b * b := by rw [← Nat.add_assoc (a * a) (a * b) (a * b)]
    _ = a * a + 2 * (a * b) + b * b := by rw [← Nat.two_mul (a * b)]

theorem two_mul_le_sq_le (a b : Nat) (hab : a ≤ b) : 2 * (a * b) ≤ a * a + b * b := by
  have hd : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  rw [hd, Nat.mul_add a a (b - a), Nat.mul_add 2 (a * a) (a * (b - a))]
  have hrhs :
      a * a + (a + (b - a)) * (a + (b - a)) =
        2 * (a * a) + 2 * (a * (b - a)) + (b - a) * (b - a) := by
    rw [expand_sq a (b - a)]
    calc
      a * a + (a * a + 2 * (a * (b - a)) + (b - a) * (b - a))
        = (a * a + (a * a + 2 * (a * (b - a)))) + (b - a) * (b - a) := by
          rw [← Nat.add_assoc (a * a) (a * a + 2 * (a * (b - a))) ((b - a) * (b - a))]
      _ = ((a * a + a * a) + 2 * (a * (b - a))) + (b - a) * (b - a) := by
          rw [← Nat.add_assoc (a * a) (a * a) (2 * (a * (b - a)))]
      _ = (2 * (a * a) + 2 * (a * (b - a))) + (b - a) * (b - a) := by
          rw [← Nat.two_mul (a * a)]
  rw [hrhs]
  exact Nat.le_add_right _ _

theorem two_mul_le_sq (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab => exact two_mul_le_sq_le a b hab
  | inr hba =>
      rw [Nat.mul_comm a b, Nat.add_comm (a * a) (b * b)]
      exact two_mul_le_sq_le b a hba

theorem natAbs_sub_sq (x y : Int) :
    (x - y).natAbs * (x - y).natAbs ≤
      2 * (x.natAbs * x.natAbs) + 2 * (y.natAbs * y.natAbs) := by
  have hle : (x - y).natAbs ≤ x.natAbs + y.natAbs := by
    have h := Int.natAbs_add_le x (-y)
    rw [← Int.sub_eq_add_neg, Int.natAbs_neg] at h
    exact h
  have hsq := Nat.mul_le_mul hle hle
  rw [expand_sq] at hsq
  have h2 := two_mul_le_sq x.natAbs y.natAbs
  have hmid :
      x.natAbs * x.natAbs + 2 * (x.natAbs * y.natAbs) + y.natAbs * y.natAbs ≤
        2 * (x.natAbs * x.natAbs) + 2 * (y.natAbs * y.natAbs) := by
    have hstep :
        x.natAbs * x.natAbs + 2 * (x.natAbs * y.natAbs) + y.natAbs * y.natAbs ≤
          x.natAbs * x.natAbs + (x.natAbs * x.natAbs + y.natAbs * y.natAbs) +
            y.natAbs * y.natAbs :=
      Nat.add_le_add_right
        (Nat.add_le_add_left h2 (x.natAbs * x.natAbs))
        (y.natAbs * y.natAbs)
    have hfold :
        x.natAbs * x.natAbs + (x.natAbs * x.natAbs + y.natAbs * y.natAbs) +
            y.natAbs * y.natAbs =
          2 * (x.natAbs * x.natAbs) + 2 * (y.natAbs * y.natAbs) := by
      calc
        x.natAbs * x.natAbs + (x.natAbs * x.natAbs + y.natAbs * y.natAbs) +
            y.natAbs * y.natAbs
          = (x.natAbs * x.natAbs + x.natAbs * x.natAbs) +
              (y.natAbs * y.natAbs + y.natAbs * y.natAbs) := by
            rw [← Nat.add_assoc (x.natAbs * x.natAbs) (x.natAbs * x.natAbs)
                (y.natAbs * y.natAbs),
              Nat.add_assoc (x.natAbs * x.natAbs + x.natAbs * x.natAbs)
                (y.natAbs * y.natAbs) (y.natAbs * y.natAbs)]
        _ = 2 * (x.natAbs * x.natAbs) + 2 * (y.natAbs * y.natAbs) := by
            rw [← Nat.two_mul (x.natAbs * x.natAbs), ← Nat.two_mul (y.natAbs * y.natAbs)]
    exact Nat.le_trans hstep (Nat.le_of_eq hfold)
  exact Nat.le_trans hsq hmid

def addList : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

def subList (xs ys : List Int) : List Int := addList xs (negList ys)

theorem subList_cons (x y : Int) (xs ys : List Int) :
    subList (x :: xs) (y :: ys) = (x - y) :: subList xs ys := by
  simp [subList, addList, negList, List.map_cons, Int.sub_eq_add_neg]

theorem sqSum_sub_le : ∀ xs ys, ys.length = xs.length →
    sqSum (subList xs ys) ≤ 2 * sqSum xs + 2 * sqSum ys
  | [], [], _ => by simp [subList, addList, negList, sqSum]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      have hlen : ys.length = xs.length := Nat.succ.inj h
      rw [subList_cons, sqSum]
      have hsum := Nat.add_le_add (natAbs_sub_sq x y) (sqSum_sub_le xs ys hlen)
      rw [nat_add_pairs, ← Nat.mul_add, ← Nat.mul_add] at hsum
      simpa [sqSum] using hsum

theorem mul_self_eq_zero (n : Nat) (h : n * n = 0) : n = 0 := by
  rcases Nat.mul_eq_zero.mp h with h | h <;> exact h

theorem subList_eq_of_sqSum_zero : ∀ xs ys,
    ys.length = xs.length → sqSum (subList xs ys) = 0 → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hz => by
      have hlen : ys.length = xs.length := Nat.succ.inj h
      rw [subList_cons, sqSum] at hz
      rcases Nat.add_eq_zero_iff.mp hz with ⟨hx, hrest⟩
      have hx0 : (x - y).natAbs = 0 := mul_self_eq_zero _ hx
      have hxy : x = y := Int.eq_of_sub_eq_zero (Int.natAbs_eq_zero.mp hx0)
      rw [hxy, subList_eq_of_sqSum_zero xs ys hlen hrest]

theorem sqSum_singleton (x : Int) : sqSum [x] = x.natAbs * x.natAbs := by
  simp [sqSum]

theorem sqSum_snoc (xs : List Int) (x : Int) :
    sqSum (xs ++ [x]) = sqSum xs + x.natAbs * x.natAbs := by
  rw [sqSum_append_eq, sqSum_singleton]

theorem negList_append (xs ys : List Int) :
    negList (xs ++ ys) = negList xs ++ negList ys := by
  simp [negList, List.map_append]

theorem negList_neg : ∀ xs, negList (negList xs) = xs
  | [] => rfl
  | x :: xs => by
      have h1 : negList (x :: xs) = -x :: negList xs := by simp [negList, List.map_cons]
      rw [h1]
      have h2 : negList (-x :: negList xs) = -(-x) :: negList (negList xs) := by
        simp [negList, List.map_cons]
      rw [h2, Int.neg_neg, negList_neg xs]

theorem dot_neg_right : ∀ xs ys, dot xs (negList ys) = -(dot xs ys)
  | [], _ => by simp [dot, Int.neg_zero]
  | _ :: _, [] => by simp [negList, dot, Int.neg_zero]
  | x :: xs, y :: ys => by
      have hys : negList (y :: ys) = -y :: negList ys := by simp [negList, List.map_cons]
      rw [hys, dot, dot, dot_neg_right xs ys, Int.mul_neg, ← Int.neg_add]

theorem sol_neg : ∀ {rows v y}, Sol rows v y → Sol rows (negList v) (negList y)
  | _, _, _, Sol.nil => Sol.nil
  | _, _, _, @Sol.cons r rs v vs y ys tail hdiag heq => by
      rw [show negList (v :: vs) = -v :: negList vs by simp [negList, List.map_cons],
        show negList (y :: ys) = -y :: negList ys by simp [negList, List.map_cons]]
      apply Sol.cons (sol_neg tail) hdiag
      rw [dot_neg_right]
      calc
        -v - -(dot r.lower ys) = -v + dot r.lower ys := by rw [Int.sub_eq_add_neg, Int.neg_neg]
        _ = dot r.lower ys + -v := by rw [Int.add_comm]
        _ = dot r.lower ys - v := by rw [← Int.sub_eq_add_neg]
        _ = -(v - dot r.lower ys) := by rw [← Int.neg_sub]
        _ = -(r.diag * y) := by rw [heq]
        _ = r.diag * -y := by rw [Int.neg_mul_eq_mul_neg]

theorem dot_add : ∀ xs ys zs, ys.length = zs.length →
    dot xs (addList ys zs) = dot xs ys + dot xs zs
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], [], _ => by simp [addList, dot]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, z :: zs, h => by
      have hlen : ys.length = zs.length := Nat.succ.inj h
      rw [addList, dot, dot, dot, dot_add xs ys zs hlen, Int.mul_add]
      exact int_add_pairs (x * y) (x * z) (dot xs ys) (dot xs zs)

theorem sub_add_sub (a b c d : Int) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Int.sub_eq_add_neg, Int.neg_add, int_add_pairs a b (-c) (-d),
    ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]

theorem sol_len_rows : ∀ {rows v y}, Sol rows v y → v.length = rows.length
  | _, _, _, Sol.nil => rfl
  | _, _, _, @Sol.cons _ rs _ vs _ _ tail _ _ => by
      simp [sol_len_rows tail]

theorem sol_len_y : ∀ {rows v y}, Sol rows v y → y.length = rows.length
  | _, _, _, Sol.nil => rfl
  | _, _, _, @Sol.cons _ rs _ _ _ ys tail _ _ => by
      simp [sol_len_y tail]

theorem sol_add : ∀ {rows v y w z}, Sol rows v y → Sol rows w z →
    Sol rows (addList v w) (addList y z)
  | _, _, _, _, _, Sol.nil, Sol.nil => Sol.nil
  | _, _, _, _, _, @Sol.cons r rs v vs y ys tail hdiag heq,
      @Sol.cons _ _ w ws z zs tail2 _ heq2 => by
      rw [show addList (v :: vs) (w :: ws) = (v + w) :: addList vs ws by simp [addList],
        show addList (y :: ys) (z :: zs) = (y + z) :: addList ys zs by simp [addList]]
      apply Sol.cons (sol_add tail tail2) hdiag
      have hlen : ys.length = zs.length := by
        have h1 := sol_len_y tail
        have h2 := sol_len_y tail2
        rw [h1, h2]
      rw [dot_add r.lower ys zs hlen, sub_add_sub, heq, heq2, ← Int.mul_add]

theorem sol_sub {rows v y w z} (hv : Sol rows v y) (hw : Sol rows w z) :
    Sol rows (subList v w) (subList y z) := by
  simpa [subList] using sol_add hv (sol_neg hw)

theorem subList_append_singleton : ∀ xs ys (a b : Int), ys.length = xs.length →
    subList (xs ++ [a]) (ys ++ [b]) = subList xs ys ++ [a - b]
  | [], [], a, b, _ => by simp [subList, addList, negList, Int.sub_eq_add_neg]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, a, b, h => by
      have hlen : ys.length = xs.length := Nat.succ.inj h
      rw [List.cons_append, List.cons_append, subList_cons,
        subList_append_singleton xs ys a b hlen, subList_cons, List.cons_append]

theorem subList_same_last (xs ys : List Int) (a : Int) (h : ys.length = xs.length) :
    subList (xs ++ [a]) (ys ++ [a]) = subList xs ys ++ [0] := by
  rw [subList_append_singleton xs ys a a h, Int.sub_self]

theorem two_sq (M : Nat) : (2 * M) * (2 * M) = 4 * M * M := by
  calc
    (2 * M) * (2 * M) = 2 * (M * (2 * M)) := by rw [Nat.mul_assoc]
    _ = 2 * (M * 2 * M) := by rw [← Nat.mul_assoc M 2 M]
    _ = 2 * (2 * M * M) := by rw [Nat.mul_comm M 2]
    _ = 2 * (2 * (M * M)) := by rw [Nat.mul_assoc]
    _ = (2 * 2) * (M * M) := by rw [← Nat.mul_assoc]
    _ = 4 * (M * M) := by rw [show 2 * 2 = 4 by decide]
    _ = 4 * M * M := by rw [Nat.mul_assoc]

theorem natAbs_last_sq (M : Nat) (c : Int) (h : 2 ≤ c.natAbs) :
    4 * M * M ≤ ((M : Int) * c).natAbs * ((M : Int) * c).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hle : 2 * M ≤ M * c.natAbs := by
    have hmul : M * 2 ≤ M * c.natAbs := Nat.mul_le_mul_left M h
    rwa [Nat.mul_comm M 2] at hmul
  have hsq := Nat.mul_le_mul hle hle
  rwa [← two_sq M]

theorem nat_trichotomy (n : Nat) : n = 0 ∨ n = 1 ∨ 2 ≤ n := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
      cases n with
      | zero => exact Or.inr (Or.inl rfl)
      | succ _ => exact Or.inr (Or.inr (Nat.le_add_left _ _))

theorem four_sum (n : Nat) : 2 * n + 2 * n = 4 * n := by
  calc
    2 * n + 2 * n = 2 * (n + n) := by rw [← Nat.mul_add]
    _ = 2 * (2 * n) := by rw [← Nat.two_mul n]
    _ = (2 * 2) * n := by rw [← Nat.mul_assoc]
    _ = 4 * n := by rw [show 2 * 2 = 4 by decide]

theorem sol_ends (M : Nat) (pre : List Row) (v y : List Int)
    (h : Sol (pre ++ [homRowOf M]) v y) :
    ∃ front c yfront, v = front ++ [(M : Int) * c] ∧ y = yfront ++ [c] := by
  induction pre generalizing v y with
  | nil =>
      simp [List.nil_append] at h
      cases v with
      | nil =>
          have hvlen := sol_len_rows h
          simp [List.length_nil, List.length_cons, Nat.zero_add] at hvlen
      | cons v0 vs =>
          cases vs with
          | cons _ _ =>
              have hvlen := sol_len_rows h
              simp [List.length_cons] at hvlen
          | nil =>
              cases y with
              | nil =>
                  have hylen := sol_len_y h
                  simp [List.length_nil, List.length_cons, Nat.zero_add] at hylen
              | cons y0 ys =>
                  cases ys with
                  | cons _ _ =>
                      have hylen := sol_len_y h
                      simp [List.length_cons] at hylen
                  | nil =>
                      cases h with
                      | cons tail _ heq =>
                          cases tail
                          simp [homRowOf, dot, Int.sub_zero] at heq
                          exact ⟨[], y0, [], by simp [heq, List.nil_append], rfl⟩
  | cons r pre ih =>
      cases v with
      | nil =>
          have hvlen := sol_len_rows h
          simp [List.length_append, List.length_cons] at hvlen
      | cons v0 vs =>
          cases y with
          | nil =>
              have hylen := sol_len_y h
              simp [List.length_append, List.length_cons] at hylen
          | cons y0 ys =>
              simp [List.cons_append] at h
              cases h with
              | cons tail _ _ =>
                  rcases ih vs ys tail with ⟨front, c, yfront, hv, hy⟩
                  exact ⟨v0 :: front, c, y0 :: yfront,
                    by rw [hv, List.cons_append], by rw [hy, List.cons_append]⟩

theorem sol_replace_hom (M : Nat) (hM : (M : Int) ≠ 0) :
    ∀ (pre : List Row) (front yfront : List Int),
      Sol (pre ++ [homRow]) (front ++ [1]) (yfront ++ [1]) →
      Sol (pre ++ [homRowOf M]) (front ++ [(M : Int)]) (yfront ++ [1])
  | [], [], [], _ => by
      apply Sol.cons Sol.nil hM
      simp [homRowOf, dot, Int.sub_zero, Int.mul_one]
  | [], _ :: _, _, h => by
      have hlen := sol_len_rows h
      simp [List.length_append, List.length_cons] at hlen
  | [], [], _ :: _, h => by
      have hlen := sol_len_y h
      simp [List.length_append, List.length_cons] at hlen
  | r :: pre, [], _, h => by
      have hlen := sol_len_rows h
      simp [List.length_append, List.length_cons] at hlen
  | r :: pre, _ :: _, [], h => by
      have hlen := sol_len_y h
      simp [List.length_append, List.length_cons] at hlen
  | r :: pre, v :: front, y :: yfront, h => by
      simp [List.cons_append] at h
      cases h with
      | cons tail hdiag heq =>
          simp [List.cons_append]
          apply Sol.cons (sol_replace_hom M hM pre front yfront tail) hdiag
          exact heq

theorem sol_mlweM (M : Nat) (hM : (M : Int) ≠ 0) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e k : List Int)
    (hbal : AllBal q B s t e k)
    (hlen : ∀ b, b ∈ B → b.length = s.length) :
    Sol (mlweRowsM M q B t s) (mlweVecM M e s) (mlweY k s) := by
  have h := sol_mlwe q hq B t s e k hbal hlen
  have h' := sol_replace_hom M hM (errorBlock q B t ++ secretBlock s)
    (negList e ++ s) (negList k ++ s) (by
      simpa [mlweRows, mlweVec, mlweY] using h)
  simpa [mlweRowsM, mlweVecM, mlweY] using h'

theorem mlwe_sqSumM (M : Nat) (e s : List Int) :
    sqSum (mlweVecM M e s) = sqSum e + sqSum s + M * M := by
  rw [mlweVecM, sqSum_append_eq, sqSum_append_eq, sqSum_negList, sqSum_singleton,
    Int.natAbs_natCast, Nat.add_assoc]

theorem mlwe_sqSumM_pos (M : Nat) (hM : 0 < M) (e s : List Int) :
    0 < sqSum (mlweVecM M e s) := by
  rw [mlwe_sqSumM]
  have hmul : 0 < M * M := Nat.mul_pos hM hM
  omega

theorem aligned_unique (M : Nat) (rows : List Row) (σ : Nat)
    (v y w z frontV frontW : List Int)
    (hvsol : Sol rows v y) (hwsol : Sol rows w z)
    (hv : v = frontV ++ [(M : Int)])
    (hw : w = frontW ++ [(M : Int)])
    (hshortV : sqSum v ≤ σ + M * M)
    (hshortW : sqSum w ≤ σ + M * M)
    (hgap : ∀ u, InLat rows u → endsWith u 0 → 0 < sqSum u → 4 * σ + M * M < sqSum u) :
    v = w := by
  have hlen : frontW.length = frontV.length := by
    have hlenV := sol_len_rows hvsol
    have hlenW := sol_len_rows hwsol
    rw [hv] at hlenV
    rw [hw] at hlenW
    simp [List.length_append] at hlenV hlenW
    omega
  have hfrontV : sqSum frontV ≤ σ := by
    have heq : sqSum v = sqSum frontV + M * M := by
      rw [hv, sqSum_snoc, Int.natAbs_natCast]
    rw [heq] at hshortV
    omega
  have hfrontW : sqSum frontW ≤ σ := by
    have heq : sqSum w = sqSum frontW + M * M := by
      rw [hw, sqSum_snoc, Int.natAbs_natCast]
    rw [heq] at hshortW
    omega
  have hdsol := sol_sub hvsol hwsol
  have hdform : subList v w = subList frontV frontW ++ [0] := by
    rw [hv, hw]
    exact subList_same_last frontV frontW (M : Int) hlen
  have hdsq : sqSum (subList v w) = sqSum (subList frontV frontW) := by
    rw [hdform, sqSum_snoc, Int.natAbs_zero, Nat.zero_mul, Nat.add_zero]
  have hdiff : sqSum (subList v w) ≤ 4 * σ := by
    rw [hdsq]
    have hle := sqSum_sub_le frontV frontW hlen
    have hpair := Nat.add_le_add
      (Nat.mul_le_mul_left 2 hfrontV) (Nat.mul_le_mul_left 2 hfrontW)
    have hfour : 2 * sqSum frontV + 2 * sqSum frontW ≤ 4 * σ := by
      calc
        2 * sqSum frontV + 2 * sqSum frontW ≤ 2 * σ + 2 * σ := hpair
        _ = 4 * σ := four_sum σ
    exact Nat.le_trans hle hfour
  have hz : sqSum (subList v w) = 0 := by
    cases Nat.eq_zero_or_pos (sqSum (subList v w)) with
    | inl hz => exact hz
    | inr hp =>
        have hgt := hgap (subList v w) ⟨subList y z, hdsol⟩
          ⟨subList frontV frontW, hdform⟩ hp
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt
          (Nat.le_trans hdiff (Nat.le_add_right (4 * σ) (M * M)))))
  have hfronts : frontV = frontW :=
    subList_eq_of_sqSum_zero frontV frontW hlen (by rw [← hdsq]; exact hz)
  rw [hv, hw, hfronts]

/-- A positive lattice vector no longer than `(-e, s, M)` is that vector or its negative
when `‖e‖² + ‖s‖² + M² < 4 M²` and every nonzero lattice vector ending in `0`
is longer than `4(‖e‖² + ‖s‖²) + M²`. -/
theorem moduleLWE_unique (M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e kvec : List Int)
    (hbal : AllBal q B s t e kvec)
    (hlen : ∀ b, b ∈ B → b.length = s.length)
    (v y : List Int)
    (hsol : Sol (mlweRowsM M q B t s) v y)
    (hpos : 0 < sqSum v)
    (hshort : sqSum v ≤ sqSum e + sqSum s + M * M)
    (hScale : sqSum e + sqSum s + M * M < 4 * M * M)
    (hgap : ∀ u, InLat (mlweRowsM M q B t s) u → endsWith u 0 → 0 < sqSum u →
        4 * (sqSum e + sqSum s) + M * M < sqSum u) :
    v = mlweVecM M e s ∨ v = negList (mlweVecM M e s) := by
  have hMint : (M : Int) ≠ 0 := by
    intro h0
    have : M = 0 := Int.ofNat_eq_zero.mp h0
    omega
  have hplant := sol_mlweM M hMint q hq B t s e kvec hbal hlen
  have hsqW : sqSum (mlweVecM M e s) ≤ sqSum e + sqSum s + M * M := by
    rw [mlwe_sqSumM]
    exact Nat.le_refl _
  have hw : mlweVecM M e s = (negList e ++ s) ++ [(M : Int)] := rfl
  rcases sol_ends M (errorBlock q B t ++ secretBlock s) v y (by
      simpa [mlweRowsM] using hsol) with
    ⟨front, c, _yfront, hv, _hy⟩
  have hvsq : sqSum v =
      sqSum front + ((M : Int) * c).natAbs * ((M : Int) * c).natAbs := by
    rw [hv, sqSum_snoc]
  rcases nat_trichotomy c.natAbs with hc0 | hc1 | hc2
  · have hc : c = 0 := Int.natAbs_eq_zero.mp hc0
    have hv0 : v = front ++ [0] := by
      simpa [hc, Int.mul_zero] using hv
    have hgt := hgap v ⟨y, hsol⟩ ⟨front, hv0⟩ hpos
    have hle : sqSum e + sqSum s + M * M ≤ 4 * (sqSum e + sqSum s) + M * M := by
      apply Nat.add_le_add_right
      exact Nat.le_mul_of_pos_left (sqSum e + sqSum s) (by decide : 0 < 4)
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (Nat.le_trans hshort hle)))
  · have hc : c = 1 ∨ c = -1 := by
      have hnab : c.natAbs = (1 : Int).natAbs := by simpa [Int.natAbs_one] using hc1
      exact Int.natAbs_eq_natAbs_iff.mp hnab
    rcases hc with hc | hc
    · have hv1 : v = front ++ [(M : Int)] := by simpa [hc, Int.mul_one] using hv
      exact Or.inl (aligned_unique M (mlweRowsM M q B t s) (sqSum e + sqSum s)
        v y (mlweVecM M e s) (mlweY kvec s) front (negList e ++ s)
        hsol hplant hv1 hw hshort hsqW hgap)
    · have hnegSol := sol_neg hsol
      have hv1 : negList v = negList front ++ [(M : Int)] := by
        rw [hv, hc, negList_append]
        simp [negList, Int.mul_neg_one, Int.neg_neg]
      have hvw := aligned_unique M (mlweRowsM M q B t s) (sqSum e + sqSum s)
        (negList v) (negList y) (mlweVecM M e s) (mlweY kvec s)
        (negList front) (negList e ++ s)
        hnegSol hplant hv1 hw (by rw [sqSum_negList]; exact hshort) hsqW hgap
      have hflip := congrArg negList hvw
      rw [negList_neg] at hflip
      exact Or.inr hflip
  · have hbig : 4 * M * M ≤ sqSum v := by
      have hlast := natAbs_last_sq M c hc2
      rw [hvsq]
      exact Nat.le_trans hlast (Nat.le_add_left _ (sqSum front))
    exact False.elim (Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hshort hScale) hbig))

/-- The march returns `(-e, s, M)` or its negative. -/
theorem moduleLWE_readout (k S M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e kvec : List Int)
    (hbal : AllBal q B s t e kvec)
    (hlen : ∀ b, b ∈ B → b.length = s.length)
    (hD : 2 ≤ (mlweRowsM M q B t s).length)
    (hSk : S ≤ bitLen (mlweRowsM M q B t s).length ^ k)
    (hsq : sqSum e + sqSum s + M * M ≤ S)
    (hScale : sqSum e + sqSum s + M * M < 4 * M * M)
    (hgap : ∀ u, InLat (mlweRowsM M q B t s) u → endsWith u 0 → 0 < sqSum u →
        4 * (sqSum e + sqSum s) + M * M < sqSum u)
    (v : List Int)
    (hv : firstSome (marchSlot (mlweRowsM M q B t s) S) 0 (S + 1) = some v) :
    (v = mlweVecM M e s ∨ v = negList (mlweVecM M e s)) ∧
      marchTime (mlweRowsM M q B t s).length S ≤
        2 ^ (bitLen (mlweRowsM M q B t s).length ^ (2 * k + 6)) := by
  have hMint : (M : Int) ≠ 0 := by
    intro h0
    have : M = 0 := Int.ofNat_eq_zero.mp h0
    omega
  have hplant := sol_mlweM M hMint q hq B t s e kvec hbal hlen
  have hlat : InLat (mlweRowsM M q B t s) (mlweVecM M e s) := ⟨mlweY kvec s, hplant⟩
  have hmain := latticeSVP k (mlweRowsM M q B t s).length S hD hSk
    (mlweRowsM M q B t s) rfl v hv
  have hle := hmain.2.2.2.2.1 (mlweVecM M e s) hlat (mlwe_sqSumM_pos M hM e s) (by
    rw [mlwe_sqSumM]
    exact hsq)
  have hshort : sqSum v ≤ sqSum e + sqSum s + M * M := by
    rw [mlwe_sqSumM] at hle
    exact hle
  rcases hmain.1 with ⟨y, hsol⟩
  exact ⟨moduleLWE_unique M hM q hq B t s e kvec hbal hlen v y hsol
      hmain.2.2.1 hshort hScale hgap,
    hmain.2.2.2.2.2⟩

/-- The march returns `(-e, s, 1)` or its negative. -/
theorem moduleLWE_readout_one (k S : Nat) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e kvec : List Int)
    (hbal : AllBal q B s t e kvec)
    (hlen : ∀ b, b ∈ B → b.length = s.length)
    (hD : 2 ≤ (mlweRows q B t s).length)
    (hSk : S ≤ bitLen (mlweRows q B t s).length ^ k)
    (hsq : sqSum e + sqSum s + 1 ≤ S)
    (hScale : sqSum e + sqSum s + 1 < 4)
    (hgap : ∀ u, InLat (mlweRows q B t s) u → endsWith u 0 → 0 < sqSum u →
        4 * (sqSum e + sqSum s) + 1 < sqSum u)
    (v : List Int)
    (hv : firstSome (marchSlot (mlweRows q B t s) S) 0 (S + 1) = some v) :
    (v = mlweVec e s ∨ v = negList (mlweVec e s)) ∧
      marchTime (mlweRows q B t s).length S ≤
        2 ^ (bitLen (mlweRows q B t s).length ^ (2 * k + 6)) := by
  have hone : (1 : Nat) * 1 = 1 := by decide
  have hfour : 4 * (1 : Nat) * 1 = 4 := by decide
  have hrows : mlweRowsM 1 q B t s = mlweRows q B t s := rfl
  have hvec : mlweVecM 1 e s = mlweVec e s := rfl
  have hmain := moduleLWE_readout k S 1 (by decide) q hq B t s e kvec hbal hlen
    (by rw [hrows]; exact hD)
    (by rw [hrows]; exact hSk)
    (by rw [hone]; exact hsq)
    (by rw [hone, hfour]; exact hScale)
    (by
      intro u hu hz hp
      rw [hone]
      exact hgap u (by rw [hrows] at hu; exact hu) hz hp)
    v (by rw [hrows]; exact hv)
  rw [hrows, hvec] at hmain
  exact hmain

/-- `M = ‖e‖² + ‖s‖² + 1` satisfies `‖e‖² + ‖s‖² + M² < 4 M²`. -/
theorem scale_closed (σ : Nat) :
    σ + (σ + 1) * (σ + 1) < 4 * (σ + 1) * (σ + 1) := by
  have hpos : 0 < σ + 1 := Nat.succ_pos σ
  have hM : σ + 1 ≤ (σ + 1) * (σ + 1) := Nat.le_mul_of_pos_left (σ + 1) hpos
  have h3 : 3 * (σ + 1) ≤ 3 * ((σ + 1) * (σ + 1)) := Nat.mul_le_mul_left 3 hM
  have hlin : σ < 3 * (σ + 1) := by omega
  have hlt : σ < 3 * ((σ + 1) * (σ + 1)) := Nat.lt_of_lt_of_le hlin h3
  have hassoc : 4 * (σ + 1) * (σ + 1) = 4 * ((σ + 1) * (σ + 1)) :=
    Nat.mul_assoc 4 (σ + 1) (σ + 1)
  have h4 : 4 * ((σ + 1) * (σ + 1)) =
      3 * ((σ + 1) * (σ + 1)) + (σ + 1) * (σ + 1) := by
    rw [show (4 : Nat) = 3 + 1 by decide, Nat.add_mul, Nat.one_mul]
  rw [hassoc, h4]
  exact Nat.add_lt_add_right hlt ((σ + 1) * (σ + 1))

/-- The march returns `(-e, s, ‖e‖² + ‖s‖² + 1)` or its negative. -/
theorem moduleLWE_readout_scaled (k S : Nat) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e kvec : List Int)
    (hbal : AllBal q B s t e kvec)
    (hlen : ∀ b, b ∈ B → b.length = s.length)
    (hD : 2 ≤ (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length)
    (hSk : S ≤ bitLen (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length ^ k)
    (hsq : sqSum e + sqSum s +
        (sqSum e + sqSum s + 1) * (sqSum e + sqSum s + 1) ≤ S)
    (hgap : ∀ u, InLat (mlweRowsM (sqSum e + sqSum s + 1) q B t s) u →
        endsWith u 0 → 0 < sqSum u →
        4 * (sqSum e + sqSum s) +
          (sqSum e + sqSum s + 1) * (sqSum e + sqSum s + 1) < sqSum u)
    (v : List Int)
    (hv : firstSome (marchSlot (mlweRowsM (sqSum e + sqSum s + 1) q B t s) S)
        0 (S + 1) = some v) :
    (v = mlweVecM (sqSum e + sqSum s + 1) e s ∨
        v = negList (mlweVecM (sqSum e + sqSum s + 1) e s)) ∧
      marchTime (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length S ≤
        2 ^ (bitLen (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length ^ (2 * k + 6)) := by
  have hM : 0 < sqSum e + sqSum s + 1 := by omega
  exact moduleLWE_readout k S (sqSum e + sqSum s + 1) hM q hq B t s e kvec hbal hlen
    hD hSk hsq (scale_closed (sqSum e + sqSum s)) hgap v hv

end March
