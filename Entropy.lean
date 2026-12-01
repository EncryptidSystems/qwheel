import March

/-
Cubical cochain complex on the mixed-radix torus `Z/n × Z/m`
of Theorem 2.4 in Multi-Radix Geometry (`MultiRadix_Final_20261107`).
The coboundary is the forward difference `(∂_a f)(x) = f(x + e_a) - f(x)`.
A closed 1-cochain has two period invariants for every pair of radices,
and the integer parameters of a closed 1-cochain are `n*m + 1` out of
`2*n*m` edges.
-/

namespace Entropy

open March

def wrap (n x : Nat) : Nat := x % n

def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => isum k f + f k

structure Cochain where
  a : Nat → Nat → Int
  b : Nat → Nat → Int

def curl (n m : Nat) (ω : Cochain) (x y : Nat) : Int :=
  ω.a x y + ω.b (wrap n (x + 1)) y - ω.a x (wrap m (y + 1)) - ω.b x y

def Closed (n m : Nat) (ω : Cochain) : Prop :=
  ∀ x y, x < n → y < m → curl n m ω x y = 0

def cobound (n m : Nat) (f : Nat → Nat → Int) : Cochain where
  a := fun x y => f (wrap n (x + 1)) y - f x y
  b := fun x y => f x (wrap m (y + 1)) - f x y

def loopA (n : Nat) (a : Nat → Nat → Int) (y : Nat) : Int :=
  isum n (fun x => a x y)

def loopB (m : Nat) (b : Nat → Nat → Int) (x : Nat) : Int :=
  isum m (fun y => b x y)

def LoopConst (n m : Nat) (b : Nat → Nat → Int) : Prop :=
  ∀ x, x < n → loopB m b (wrap n (x + 1)) = loopB m b x

def Agree (n m : Nat) (ω τ : Cochain) : Prop :=
  ∀ x y, x < n → y < m → ω.a x y = τ.a x y ∧ ω.b x y = τ.b x y

theorem isum_zero (k : Nat) : isum k (fun _ => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show isum (k + 1) (fun _ => (0 : Int)) = isum k (fun _ => 0) + 0 from rfl, ih]
    omega

theorem isum_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i = g i) :
    isum k f = isum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show isum (k + 1) f = isum k f + f k from rfl,
      show isum (k + 1) g = isum k g + g k from rfl,
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem isum_add (k : Nat) (f g : Nat → Int) :
    isum k (fun i => f i + g i) = isum k f + isum k g := by
  induction k with
  | zero =>
    rw [show isum 0 (fun i => f i + g i) = 0 from rfl,
      show isum 0 f = 0 from rfl, show isum 0 g = 0 from rfl]
    omega
  | succ k ih =>
    rw [show isum (k + 1) (fun i => f i + g i) =
        isum k (fun i => f i + g i) + (f k + g k) from rfl,
      show isum (k + 1) f = isum k f + f k from rfl,
      show isum (k + 1) g = isum k g + g k from rfl, ih]
    omega

theorem isum_sub (k : Nat) (f g : Nat → Int) :
    isum k (fun t => f t - g t) = isum k f - isum k g := by
  induction k with
  | zero =>
    rw [show isum 0 (fun t => f t - g t) = 0 from rfl,
      show isum 0 f = 0 from rfl, show isum 0 g = 0 from rfl]
    omega
  | succ k ih =>
    rw [show isum (k + 1) (fun t => f t - g t) =
        isum k (fun t => f t - g t) + (f k - g k) from rfl,
      show isum (k + 1) f = isum k f + f k from rfl,
      show isum (k + 1) g = isum k g + g k from rfl, ih]
    omega

theorem isum_from (k : Nat) (f : Nat → Int) :
    isum (k + 1) f = f 0 + isum k (fun i => f (i + 1)) := by
  induction k with
  | zero =>
    rw [show isum 1 f = isum 0 f + f 0 from rfl,
      show isum 0 f = 0 from rfl,
      show isum 0 (fun i => f (i + 1)) = 0 from rfl]
    omega
  | succ k ih =>
    rw [show isum (k + 2) f = isum (k + 1) f + f (k + 1) from rfl, ih,
      show isum (k + 1) (fun i => f (i + 1)) =
        isum k (fun i => f (i + 1)) + f (k + 1) from rfl]
    omega

theorem isum_head (m : Nat) (hm : 0 < m) (f : Nat → Int) :
    isum m f = f 0 + isum (m - 1) (fun i => f (i + 1)) := by
  match m with
  | 0 => omega
  | k + 1 =>
    have hk : (k + 1) - 1 = k := by omega
    rw [hk]
    exact isum_from k f

theorem isum_telescope (k : Nat) (g : Nat → Int) :
    isum k (fun x => g (x + 1) - g x) = g k - g 0 := by
  induction k with
  | zero =>
    rw [show isum 0 (fun x => g (x + 1) - g x) = 0 from rfl]
    omega
  | succ k ih =>
    rw [show isum (k + 1) (fun x => g (x + 1) - g x) =
        isum k (fun x => g (x + 1) - g x) + (g (k + 1) - g k) from rfl, ih]
    omega

theorem isum_cycle (n : Nat) (g : Nat → Int) (hn : 0 < n) :
    isum n (fun x => g (wrap n (x + 1)) - g x) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have hpre : isum n (fun x => g (wrap (n + 1) (x + 1)) - g x) =
        isum n (fun x => g (x + 1) - g x) := by
      apply isum_congr
      intro i hi
      have hlt : i + 1 < n + 1 := Nat.succ_lt_succ hi
      rw [wrap, Nat.mod_eq_of_lt hlt]
    rw [show isum (n + 1) (fun x => g (wrap (n + 1) (x + 1)) - g x) =
        isum n (fun x => g (wrap (n + 1) (x + 1)) - g x) +
          (g (wrap (n + 1) (n + 1)) - g n) from rfl, hpre, isum_telescope]
    rw [show wrap (n + 1) (n + 1) = 0 by rw [wrap, Nat.mod_self]]
    omega

theorem isum_isum_comm (p q : Nat) (f : Nat → Nat → Int) :
    isum p (fun x => isum q (fun t => f x t)) =
      isum q (fun t => isum p (fun x => f x t)) := by
  induction q with
  | zero =>
    have h0 : isum p (fun x => isum 0 (fun t => f x t)) = isum p (fun _ => (0 : Int)) := by
      apply isum_congr
      intro x _
      rfl
    rw [h0, isum_zero]
    rfl
  | succ q ih =>
    have hstep : isum p (fun x => isum (q + 1) (fun t => f x t)) =
        isum p (fun x => isum q (fun t => f x t) + f x q) := by
      apply isum_congr
      intro x _
      rfl
    have hL : isum p (fun x => isum (q + 1) (fun t => f x t)) =
        isum p (fun x => isum q (fun t => f x t)) + isum p (fun x => f x q) := by
      rw [hstep, isum_add]
    have hR : isum (q + 1) (fun t => isum p (fun x => f x t)) =
        isum q (fun t => isum p (fun x => f x t)) + isum p (fun x => f x q) := rfl
    rw [hL, ih, hR]

theorem isum_indicator (k : Nat) (hk : 0 < k) (p : Int) :
    isum k (fun x => if x = 0 then p else 0) = p := by
  cases k with
  | zero => omega
  | succ k =>
    rw [isum_from]
    have htail : isum k (fun i => if i + 1 = 0 then p else 0) =
        isum k (fun _ => (0 : Int)) := by
      apply isum_congr
      intro i _
      rw [ite_eq_right (Nat.succ_ne_zero i)]
    rw [show (if (0 : Nat) = 0 then p else 0) = p by simp, htail, isum_zero]
    omega

/-- The curl of a forward-difference coboundary is zero. -/
theorem cobound_closed (n m : Nat) (f : Nat → Nat → Int) :
    Closed n m (cobound n m f) := by
  intro x y _ _
  show (f (wrap n (x + 1)) y - f x y) +
      (f (wrap n (x + 1)) (wrap m (y + 1)) - f (wrap n (x + 1)) y) -
      (f (wrap n (x + 1)) (wrap m (y + 1)) - f x (wrap m (y + 1))) -
      (f x (wrap m (y + 1)) - f x y) = 0
  omega

theorem cobound_periodA (n m : Nat) (hn : 0 < n) (f : Nat → Nat → Int) (y : Nat) :
    loopA n (cobound n m f).a y = 0 := by
  unfold loopA cobound
  exact isum_cycle n (fun x => f x y) hn

theorem cobound_periodB (n m : Nat) (hm : 0 < m) (f : Nat → Nat → Int) (x : Nat) :
    loopB m (cobound n m f).b x = 0 := by
  unfold loopB cobound
  exact isum_cycle m (fun y => f x y) hm

def aRow (n : Nat) (a0 : Nat → Int) (b : Nat → Nat → Int) : Nat → Nat → Int
  | 0, x => a0 x
  | y + 1, x => aRow n a0 b y x + b (wrap n (x + 1)) y - b x y

theorem aRow_formula (n : Nat) (a0 : Nat → Int) (b : Nat → Nat → Int) (y x : Nat) :
    aRow n a0 b y x =
      a0 x + isum y (fun t => b (wrap n (x + 1)) t - b x t) := by
  induction y with
  | zero =>
    rw [show aRow n a0 b 0 x = a0 x from rfl,
      show isum 0 (fun t => b (wrap n (x + 1)) t - b x t) = 0 from rfl]
    omega
  | succ y ih =>
    rw [show aRow n a0 b (y + 1) x =
        aRow n a0 b y x + b (wrap n (x + 1)) y - b x y from rfl, ih,
      show isum (y + 1) (fun t => b (wrap n (x + 1)) t - b x t) =
        isum y (fun t => b (wrap n (x + 1)) t - b x t) +
          (b (wrap n (x + 1)) y - b x y) from rfl]
    omega

theorem closed_row (n m : Nat) (ω : Cochain) (h : Closed n m ω)
    (x y : Nat) (hx : x < n) (hy : y < m) :
    ω.a x y = ω.a x 0 + isum y (fun t => ω.b (wrap n (x + 1)) t - ω.b x t) := by
  induction y with
  | zero =>
    rw [show isum 0 (fun t => ω.b (wrap n (x + 1)) t - ω.b x t) = 0 from rfl]
    omega
  | succ y ih =>
    have hy' : y < m := Nat.lt_of_succ_lt hy
    have ihx := ih hy'
    have hcurl := h x y hx hy'
    unfold curl at hcurl
    have hw : wrap m (y + 1) = y + 1 := Nat.mod_eq_of_lt hy
    rw [hw] at hcurl
    have hnext : ω.a x (y + 1) =
        ω.a x y + ω.b (wrap n (x + 1)) y - ω.b x y := by
      omega
    rw [hnext, ihx,
      show isum (y + 1) (fun t => ω.b (wrap n (x + 1)) t - ω.b x t) =
        isum y (fun t => ω.b (wrap n (x + 1)) t - ω.b x t) +
          (ω.b (wrap n (x + 1)) y - ω.b x y) from rfl]
    omega

/-- Vertical loop sums of a closed 1-cochain agree on adjacent columns. -/
theorem closed_loopConst (n m : Nat) (hm : 0 < m) (ω : Cochain) (h : Closed n m ω) :
    LoopConst n m ω.b := by
  intro x hx
  have hym : m - 1 < m := by omega
  have hrow := closed_row n m ω h x (m - 1) hx hym
  have hcurl := h x (m - 1) hx hym
  unfold curl at hcurl
  have hw : wrap m ((m - 1) + 1) = 0 := by
    have hm1 : (m - 1) + 1 = m := by omega
    rw [hm1, wrap, Nat.mod_self]
  rw [hw, hrow] at hcurl
  have hsum : isum m (fun t => ω.b (wrap n (x + 1)) t - ω.b x t) = 0 := by
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1]
    rw [show isum ((m - 1) + 1) (fun t => ω.b (wrap n (x + 1)) t - ω.b x t) =
        isum (m - 1) (fun t => ω.b (wrap n (x + 1)) t - ω.b x t) +
          (ω.b (wrap n (x + 1)) (m - 1) - ω.b x (m - 1)) from rfl]
    omega
  rw [isum_sub] at hsum
  have hdiff : loopB m ω.b (wrap n (x + 1)) - loopB m ω.b x = 0 := by
    unfold loopB
    exact hsum
  exact Int.eq_of_sub_eq_zero hdiff

theorem loopB_const (n m : Nat) (b : Nat → Nat → Int) (h : LoopConst n m b)
    (x : Nat) (hx : x < n) : loopB m b x = loopB m b 0 := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have hx' : x < n := Nat.lt_of_succ_lt hx
    have hstep := h x hx'
    have hw : wrap n (x + 1) = x + 1 := Nat.mod_eq_of_lt hx
    rw [hw] at hstep
    rw [hstep]
    exact ih hx'

theorem loopA_eval (n m : Nat) (hn : 0 < n) (ω : Cochain) (h : Closed n m ω)
    (y : Nat) (hy : y < m) :
    loopA n ω.a y = isum n (fun x => ω.a x 0) := by
  unfold loopA
  have hpt : isum n (fun x => ω.a x y) =
      isum n (fun x => ω.a x 0 + isum y (fun t =>
        ω.b (wrap n (x + 1)) t - ω.b x t)) := by
    apply isum_congr
    intro x hx
    exact closed_row n m ω h x y hx hy
  rw [hpt, isum_add, isum_isum_comm]
  have hzero : isum y (fun t => isum n (fun x =>
      ω.b (wrap n (x + 1)) t - ω.b x t)) = 0 := by
    rw [isum_congr y _ (fun _ => (0 : Int)) (fun t _ =>
      isum_cycle n (fun x => ω.b x t) hn), isum_zero]
  rw [hzero]
  omega

/-- On a closed 1-cochain both loop sums are constant, for every pair of radices. -/
theorem two_periods (n m : Nat) (hn : 0 < n) (hm : 0 < m) (ω : Cochain)
    (h : Closed n m ω) (x y : Nat) (hx : x < n) (hy : y < m) :
    loopA n ω.a y = loopA n ω.a 0 ∧ loopB m ω.b x = loopB m ω.b 0 := by
  constructor
  · rw [loopA_eval n m hn ω h y hy, loopA_eval n m hn ω h 0 hm]
  · exact loopB_const n m ω.b (closed_loopConst n m hm ω h) x hx

def bOf (m : Nat) (bTail : Nat → Nat → Int) (S : Int) (x y : Nat) : Int :=
  if y = 0 then S - isum (m - 1) (fun t => bTail x (t + 1)) else bTail x y

theorem loopB_bOf (m : Nat) (hm : 0 < m) (bTail : Nat → Nat → Int) (S : Int) (x : Nat) :
    loopB m (bOf m bTail S) x = S := by
  unfold loopB
  rw [isum_head m hm (fun y => bOf m bTail S x y)]
  have h0 : bOf m bTail S x 0 = S - isum (m - 1) (fun t => bTail x (t + 1)) := by
    unfold bOf
    rw [ite_eq_left rfl]
  have htail : isum (m - 1) (fun i => bOf m bTail S x (i + 1)) =
      isum (m - 1) (fun t => bTail x (t + 1)) := by
    apply isum_congr
    intro i _
    unfold bOf
    rw [ite_eq_right (Nat.succ_ne_zero i)]
  rw [h0, htail]
  omega

theorem loopConst_bOf (n m : Nat) (hm : 0 < m) (bTail : Nat → Nat → Int) (S : Int) :
    LoopConst n m (bOf m bTail S) := by
  intro x _
  rw [loopB_bOf m hm bTail S (wrap n (x + 1)), loopB_bOf m hm bTail S x]

theorem curl_interior (n m : Nat) (a0 : Nat → Int) (b : Nat → Nat → Int)
    (x y : Nat) (hy : y + 1 < m) :
    curl n m ⟨fun x y => aRow n a0 b y x, b⟩ x y = 0 := by
  have hw : wrap m (y + 1) = y + 1 := Nat.mod_eq_of_lt hy
  show aRow n a0 b y x + b (wrap n (x + 1)) y - aRow n a0 b (wrap m (y + 1)) x - b x y = 0
  rw [hw, show aRow n a0 b (y + 1) x =
      aRow n a0 b y x + b (wrap n (x + 1)) y - b x y from rfl]
  omega

theorem curl_seam (n m : Nat) (hm : 0 < m) (a0 : Nat → Int) (b : Nat → Nat → Int)
    (hb : LoopConst n m b) (x : Nat) (hx : x < n) :
    curl n m ⟨fun x y => aRow n a0 b y x, b⟩ x (m - 1) = 0 := by
  have hw : wrap m ((m - 1) + 1) = 0 := by
    have hm1 : (m - 1) + 1 = m := by omega
    rw [hm1, wrap, Nat.mod_self]
  have hlast : aRow n a0 b m x =
      aRow n a0 b (m - 1) x + b (wrap n (x + 1)) (m - 1) - b x (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1]
    rfl
  have hback : aRow n a0 b m x = a0 x := by
    rw [aRow_formula, isum_sub]
    have heq : isum m (fun t => b (wrap n (x + 1)) t) - isum m (fun t => b x t) = 0 := by
      have hloop := hb x hx
      unfold loopB at hloop
      exact Int.sub_eq_zero_of_eq hloop
    rw [heq]
    omega
  have hface : aRow n a0 b (m - 1) x + b (wrap n (x + 1)) (m - 1) - b x (m - 1) =
      a0 x := by
    rw [← hlast, hback]
  show aRow n a0 b (m - 1) x + b (wrap n (x + 1)) (m - 1) -
      aRow n a0 b (wrap m ((m - 1) + 1)) x - b x (m - 1) = 0
  rw [hw, show aRow n a0 b 0 x = a0 x from rfl]
  omega

structure Data where
  a0 : Nat → Int
  bTail : Nat → Nat → Int
  period : Int

def toCochain (n m : Nat) (d : Data) : Cochain where
  a := fun x y => aRow n d.a0 (bOf m d.bTail d.period) y x
  b := bOf m d.bTail d.period

def fromCochain (_n m : Nat) (ω : Cochain) : Data where
  a0 := fun x => ω.a x 0
  bTail := ω.b
  period := loopB m ω.b 0

theorem toCochain_closed (n m : Nat) (hm : 0 < m) (d : Data) :
    Closed n m (toCochain n m d) := by
  intro x y hx hy
  have hb := loopConst_bOf n m hm d.bTail d.period
  cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hy) with
  | inl hy1 =>
    simpa [toCochain] using curl_interior n m d.a0 (bOf m d.bTail d.period) x y hy1
  | inr hy1 =>
    have hyeq : y = m - 1 := by omega
    rw [hyeq]
    simpa [toCochain] using
      curl_seam n m hm d.a0 (bOf m d.bTail d.period) hb x hx

theorem from_to_a0 (n m : Nat) (d : Data) (x : Nat) :
    (fromCochain n m (toCochain n m d)).a0 x = d.a0 x := by
  show aRow n d.a0 (bOf m d.bTail d.period) 0 x = d.a0 x
  rfl

theorem from_to_period (n m : Nat) (hm : 0 < m) (d : Data) :
    (fromCochain n m (toCochain n m d)).period = d.period := by
  show loopB m (bOf m d.bTail d.period) 0 = d.period
  exact loopB_bOf m hm d.bTail d.period 0

theorem from_to_tail (n m : Nat) (d : Data) (x y : Nat) (hy : 0 < y) :
    (fromCochain n m (toCochain n m d)).bTail x y = d.bTail x y := by
  show bOf m d.bTail d.period x y = d.bTail x y
  rw [bOf, ite_eq_right (Nat.ne_of_gt hy)]

theorem bOf_closed (n m : Nat) (hm : 0 < m) (ω : Cochain) (hloop : LoopConst n m ω.b)
    (x y : Nat) (hx : x < n) (hy : y < m) :
    bOf m ω.b (loopB m ω.b 0) x y = ω.b x y := by
  cases y with
  | zero =>
    have hconst : loopB m ω.b x = loopB m ω.b 0 := loopB_const n m ω.b hloop x hx
    have hsplit : loopB m ω.b x =
        ω.b x 0 + isum (m - 1) (fun i => ω.b x (i + 1)) := by
      unfold loopB
      exact isum_head m hm (fun y => ω.b x y)
    rw [hsplit] at hconst
    unfold bOf
    rw [ite_eq_left rfl]
    omega
  | succ y =>
    rw [bOf, ite_eq_right (Nat.succ_ne_zero y)]

/-- A closed 1-cochain agrees on the grid with the cochain rebuilt from its parameters. -/
theorem closed_agrees (n m : Nat) (hn : 0 < n) (hm : 0 < m) (ω : Cochain)
    (h : Closed n m ω) (x y : Nat) (hx : x < n) (hy : y < m) :
    ω.a x y = (toCochain n m (fromCochain n m ω)).a x y ∧
      ω.b x y = (toCochain n m (fromCochain n m ω)).b x y := by
  have hloop := closed_loopConst n m hm ω h
  constructor
  · have hformula := aRow_formula n (fun z => ω.a z 0) (bOf m ω.b (loopB m ω.b 0)) y x
    have hcong : isum y (fun t =>
        bOf m ω.b (loopB m ω.b 0) (wrap n (x + 1)) t -
          bOf m ω.b (loopB m ω.b 0) x t) =
        isum y (fun t => ω.b (wrap n (x + 1)) t - ω.b x t) := by
      apply isum_congr
      intro t ht
      have ht' : t < m := Nat.lt_of_lt_of_le ht (Nat.le_of_lt hy)
      have hxw : wrap n (x + 1) < n := by
        rw [wrap]
        exact Nat.mod_lt (x + 1) hn
      rw [bOf_closed n m hm ω hloop _ t hxw ht', bOf_closed n m hm ω hloop x t hx ht']
    show ω.a x y = aRow n (fun z => ω.a z 0) (bOf m ω.b (loopB m ω.b 0)) y x
    rw [hformula, hcong]
    exact closed_row n m ω h x y hx hy
  · show ω.b x y = bOf m ω.b (loopB m ω.b 0) x y
    exact (bOf_closed n m hm ω hloop x y hx hy).symm

def vertexCount (n m : Nat) : Nat := n * m

def edgeCount (n m : Nat) : Nat := 2 * n * m

def closedDof (n m : Nat) : Nat := n * m + 1

def savedDof (n m : Nat) : Nat := n * m - 1

theorem edgeCount_vertices (n m : Nat) : edgeCount n m = 2 * vertexCount n m := by
  unfold edgeCount vertexCount
  exact Nat.mul_assoc 2 n m

theorem param_eq_dof (n m : Nat) (hm : 0 < m) :
    n + n * (m - 1) + 1 = closedDof n m := by
  unfold closedDof
  have h : (m - 1) + 1 = m := by omega
  have hmul : n * (m - 1) + n = n * m := by
    rw [← h]
    exact (Nat.mul_add_one n (m - 1)).symm
  calc
    n + n * (m - 1) + 1 = n * (m - 1) + n + 1 := by omega
    _ = n * m + 1 := by rw [hmul]

theorem closedDof_rank (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    closedDof n m = vertexCount n m - 1 + 2 := by
  unfold closedDof vertexCount
  have hnm : 0 < n * m := Nat.lt_of_lt_of_le hm (Nat.le_mul_of_pos_left m hn)
  have hone : 1 ≤ n * m := Nat.succ_le_of_lt hnm
  have hc : n * m - 1 + 1 = n * m := Nat.sub_add_cancel hone
  have h1 : n * m + 1 = (n * m - 1 + 1) + 1 := by rw [hc]
  have h2 : (n * m - 1 + 1) + 1 = n * m - 1 + 2 := by omega
  exact h1.trans h2

theorem half_edges (n m : Nat) : 2 * closedDof n m = edgeCount n m + 2 := by
  unfold closedDof edgeCount
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]

/-- For radices at least 2 the closed count is strictly below the edge count. -/
theorem dof_lt_edges (n m : Nat) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    closedDof n m < edgeCount n m := by
  unfold closedDof edgeCount
  have hmul : 2 * 2 ≤ n * m := Nat.mul_le_mul hn hm
  have h4 : 4 ≤ n * m := by
    have h22 : 2 * 2 = 4 := by decide
    rwa [h22] at hmul
  have h1 : 1 < n * m := by omega
  have hsum : n * m + n * m = 2 * n * m := by
    rw [← Nat.two_mul (n * m)]
    exact (Nat.mul_assoc 2 n m).symm
  rw [← hsum]
  exact Nat.add_lt_add_left h1 (n * m)

theorem two_sub_gap (A : Nat) (h : 1 ≤ A) : (A + A) - (A + 1) = A - 1 := by
  have hc : A - 1 + 1 = A := Nat.sub_add_cancel h
  have hsum : (A - 1) + (A + 1) = A + A := by
    rw [Nat.add_comm A 1, ← Nat.add_assoc, hc]
  have hle : A + 1 ≤ A + A := Nat.add_le_add_left h A
  have hrec : (A + 1) + ((A + A) - (A + 1)) = A + A := Nat.add_sub_of_le hle
  have hsum' : (A + 1) + (A - 1) = A + A := by
    rw [Nat.add_comm (A + 1) (A - 1)]
    exact hsum
  exact (Nat.add_left_cancel (hsum'.trans hrec.symm)).symm

theorem saved_count (n m : Nat) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    edgeCount n m - closedDof n m = savedDof n m := by
  have hmul : 2 * 2 ≤ n * m := Nat.mul_le_mul hn hm
  have h4 : 4 ≤ n * m := by
    have h22 : 2 * 2 = 4 := by decide
    rwa [h22] at hmul
  have hone : 1 ≤ n * m := Nat.le_trans (by decide : 1 ≤ 4) h4
  have hgap := two_sub_gap (n * m) hone
  have hAA : n * m + n * m = edgeCount n m := by
    unfold edgeCount
    rw [← Nat.two_mul (n * m)]
    exact (Nat.mul_assoc 2 n m).symm
  have hA1 : n * m + 1 = closedDof n m := by unfold closedDof; rfl
  have hS : n * m - 1 = savedDof n m := by unfold savedDof; rfl
  rw [hAA, hA1, hS] at hgap
  exact hgap

def prism (ω : Cochain) (x y : Nat) : Int :=
  isum x (fun i => ω.a i 0) + isum y (fun t => ω.b x t)

theorem prism_a_step (n m : Nat) (ω : Cochain) (h : Closed n m ω)
    (x y : Nat) (hx : x + 1 < n) (hy : y < m) :
    prism ω (x + 1) y - prism ω x y = ω.a x y := by
  have hx0 : x < n := Nat.lt_of_succ_lt hx
  have hw : wrap n (x + 1) = x + 1 := Nat.mod_eq_of_lt hx
  have hrow := closed_row n m ω h x y hx0 hy
  rw [hw] at hrow
  have hsum : isum (x + 1) (fun i => ω.a i 0) =
      isum x (fun i => ω.a i 0) + ω.a x 0 := rfl
  have hd : isum y (fun t => ω.b (x + 1) t - ω.b x t) =
      isum y (fun t => ω.b (x + 1) t) - isum y (fun t => ω.b x t) :=
    isum_sub y (fun t => ω.b (x + 1) t) (fun t => ω.b x t)
  have hgoal : prism ω (x + 1) y - prism ω x y =
      ω.a x 0 + (isum y (fun t => ω.b (x + 1) t) - isum y (fun t => ω.b x t)) := by
    unfold prism
    rw [hsum]
    omega
  rw [hgoal, ← hd, ← hrow]

theorem prism_a_seam (n m : Nat) (hn : 0 < n) (ω : Cochain) (h : Closed n m ω)
    (ha : loopA n ω.a 0 = 0) (y : Nat) (hy : y < m) :
    prism ω 0 y - prism ω (n - 1) y = ω.a (n - 1) y := by
  have hx : n - 1 < n := by omega
  have hwn : wrap n ((n - 1) + 1) = 0 := by
    have : (n - 1) + 1 = n := by omega
    rw [this, wrap, Nat.mod_self]
  have hrow := closed_row n m ω h (n - 1) y hx hy
  rw [hwn] at hrow
  have hper : isum n (fun i => ω.a i 0) = 0 := by
    unfold loopA at ha
    exact ha
  have hsplit : isum n (fun i => ω.a i 0) =
      isum (n - 1) (fun i => ω.a i 0) + ω.a (n - 1) 0 := by
    have hn1 : n = (n - 1) + 1 := by omega
    rw [hn1]
    rfl
  have htail : isum (n - 1) (fun i => ω.a i 0) + ω.a (n - 1) 0 = 0 := by
    rw [← hsplit, hper]
  have hd : isum y (fun t => ω.b 0 t - ω.b (n - 1) t) =
      isum y (fun t => ω.b 0 t) - isum y (fun t => ω.b (n - 1) t) :=
    isum_sub y (fun t => ω.b 0 t) (fun t => ω.b (n - 1) t)
  have hgoal : prism ω 0 y - prism ω (n - 1) y =
      (isum y (fun t => ω.b 0 t) - isum y (fun t => ω.b (n - 1) t)) -
        isum (n - 1) (fun i => ω.a i 0) := by
    unfold prism
    rw [show isum 0 (fun i => ω.a i 0) = 0 from rfl]
    omega
  have hshift : isum y (fun t => ω.b 0 t - ω.b (n - 1) t) -
      isum (n - 1) (fun i => ω.a i 0) =
      ω.a (n - 1) 0 + isum y (fun t => ω.b 0 t - ω.b (n - 1) t) := by
    omega
  rw [hgoal]
  have hmid : (isum y (fun t => ω.b 0 t) - isum y (fun t => ω.b (n - 1) t)) -
      isum (n - 1) (fun i => ω.a i 0) =
      isum y (fun t => ω.b 0 t - ω.b (n - 1) t) - isum (n - 1) (fun i => ω.a i 0) := by
    rw [hd]
  rw [hmid, hshift]
  exact hrow.symm

theorem prism_b_step (ω : Cochain) (x y : Nat) :
    prism ω x (y + 1) - prism ω x y = ω.b x y := by
  unfold prism
  rw [show isum (y + 1) (fun t => ω.b x t) =
      isum y (fun t => ω.b x t) + ω.b x y from rfl]
  omega

theorem prism_b_seam (n m : Nat) (hm : 0 < m) (ω : Cochain)
    (h : Closed n m ω) (hb : loopB m ω.b 0 = 0) (x : Nat) (hx : x < n) :
    prism ω x 0 - prism ω x (m - 1) = ω.b x (m - 1) := by
  have hconst : loopB m ω.b x = loopB m ω.b 0 :=
    loopB_const n m ω.b (closed_loopConst n m hm ω h) x hx
  have hloop : isum m (fun t => ω.b x t) = 0 := by
    have hzero : loopB m ω.b x = 0 := by rw [hconst, hb]
    unfold loopB at hzero
    exact hzero
  have hsplit : isum m (fun t => ω.b x t) =
      isum (m - 1) (fun t => ω.b x t) + ω.b x (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1]
    rfl
  have htail : isum (m - 1) (fun t => ω.b x t) + ω.b x (m - 1) = 0 := by
    rw [← hsplit, hloop]
  unfold prism
  rw [show isum 0 (fun t => ω.b x t) = 0 from rfl]
  omega

/-- A closed 1-cochain with both periods zero agrees with a forward-difference coboundary. -/
theorem cobound_of_zero_periods (n m : Nat) (hn : 0 < n) (hm : 0 < m) (ω : Cochain)
    (h : Closed n m ω) (ha : loopA n ω.a 0 = 0) (hb : loopB m ω.b 0 = 0) :
    Agree n m ω (cobound n m (prism ω)) := by
  intro x y hx hy
  constructor
  · show ω.a x y = prism ω (wrap n (x + 1)) y - prism ω x y
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hx) with
    | inl hx1 =>
      have hx1' : x + 1 < n := hx1
      rw [show wrap n (x + 1) = x + 1 from Nat.mod_eq_of_lt hx1']
      exact (prism_a_step n m ω h x y hx1' hy).symm
    | inr hx1 =>
      have hx1' : x + 1 = n := hx1
      have hxeq : x = n - 1 := by omega
      rw [show wrap n (x + 1) = 0 by rw [hx1', wrap, Nat.mod_self], hxeq]
      exact (prism_a_seam n m hn ω h ha y hy).symm
  · show ω.b x y = prism ω x (wrap m (y + 1)) - prism ω x y
    cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hy) with
    | inl hy1 =>
      have hy1' : y + 1 < m := hy1
      rw [show wrap m (y + 1) = y + 1 from Nat.mod_eq_of_lt hy1']
      exact (prism_b_step ω x y).symm
    | inr hy1 =>
      have hy1' : y + 1 = m := hy1
      have hyeq : y = m - 1 := by omega
      rw [show wrap m (y + 1) = 0 by rw [hy1', wrap, Nat.mod_self], hyeq]
      exact (prism_b_seam n m hm ω h hb x hx).symm

theorem agree_loopA (n m : Nat) (hm : 0 < m) (ω τ : Cochain) (h : Agree n m ω τ) :
    loopA n ω.a 0 = loopA n τ.a 0 := by
  unfold loopA
  apply isum_congr
  intro x hx
  exact (h x 0 hx hm).1

theorem agree_loopB (n m : Nat) (hn : 0 < n) (ω τ : Cochain) (h : Agree n m ω τ) :
    loopB m ω.b 0 = loopB m τ.b 0 := by
  unfold loopB
  apply isum_congr
  intro y hy
  exact (h 0 y hn hy).2

theorem zero_periods_of_cobound (n m : Nat) (hn : 0 < n) (hm : 0 < m)
    (ω : Cochain) (f : Nat → Nat → Int) (h : Agree n m ω (cobound n m f)) :
    loopA n ω.a 0 = 0 ∧ loopB m ω.b 0 = 0 := by
  constructor
  · rw [agree_loopA n m hm ω (cobound n m f) h]
    exact cobound_periodA n m hn f 0
  · rw [agree_loopB n m hn ω (cobound n m f) h]
    exact cobound_periodB n m hm f 0

/-- A closed 1-cochain agrees with a coboundary exactly when both periods vanish. -/
theorem torus_h1 (n m : Nat) (hn : 0 < n) (hm : 0 < m) (ω : Cochain) (h : Closed n m ω) :
    (∃ f, Agree n m ω (cobound n m f)) ↔
      loopA n ω.a 0 = 0 ∧ loopB m ω.b 0 = 0 := by
  constructor
  · intro ⟨f, hf⟩
    exact zero_periods_of_cobound n m hn hm ω f hf
  · intro hp
    exact ⟨prism ω, cobound_of_zero_periods n m hn hm ω h hp.1 hp.2⟩

def periodCochain (p q : Int) : Cochain where
  a := fun x _ => if x = 0 then p else 0
  b := fun _ y => if y = 0 then q else 0

theorem periodCochain_closed (n m : Nat) (p q : Int) : Closed n m (periodCochain p q) := by
  intro x y _ _
  show (if x = 0 then p else 0) + (if y = 0 then q else 0) -
      (if x = 0 then p else 0) - (if y = 0 then q else 0) = 0
  omega

theorem periodCochain_A (n : Nat) (hn : 0 < n) (p q : Int) (y : Nat) :
    loopA n (periodCochain p q).a y = p := by
  unfold loopA periodCochain
  exact isum_indicator n hn p

theorem periodCochain_B (m : Nat) (hm : 0 < m) (p q : Int) (x : Nat) :
    loopB m (periodCochain p q).b x = q := by
  unfold loopB periodCochain
  exact isum_indicator m hm q

/-- Both integer periods occur, for every pair of radices. -/
theorem periods_realized (n m : Nat) (hn : 0 < n) (hm : 0 < m) (p q : Int) :
    Closed n m (periodCochain p q) ∧
      loopA n (periodCochain p q).a 0 = p ∧
      loopB m (periodCochain p q).b 0 = q := by
  exact ⟨periodCochain_closed n m p q, periodCochain_A n hn p q 0,
    periodCochain_B m hm p q 0⟩

/-- The march on the closed-cochain dimension `n*m + 1`. -/
theorem torus_march (k n m s : Nat) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hs : s ≤ bitLen (closedDof n m) ^ k) :
    marchTime (closedDof n m) s ≤ 2 ^ (bitLen (closedDof n m) ^ (2 * k + 6)) := by
  have hmul : 2 * 2 ≤ n * m := Nat.mul_le_mul hn hm
  have h4 : 4 ≤ n * m := by
    have h22 : 2 * 2 = 4 := by decide
    rwa [h22] at hmul
  have hN : 2 ≤ closedDof n m := by
    unfold closedDof
    exact Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_trans h4 (Nat.le_add_right (n * m) 1))
  exact marchTime_quasiPolyTime k (closedDof n m) s hN hs

end Entropy
