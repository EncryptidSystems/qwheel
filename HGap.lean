import MLWE

/-
The gap hypothesis `hgap` of `moduleLWE_readout`, `moduleLWE_readout_one` and
`moduleLWE_readout_scaled`.

Results.

* (A) `endsZero_iff`, `endsZero_iff_qRows`: a lattice vector of `mlweRowsM M q B t s`
  ends in `0` exactly when it is `x ++ z ++ [0]` with `x_j ≡ ⟨b_j, z⟩ (mod q)`.
  `hgap_iff_gapAbove`: `hgap` is the bound `λ₁(qRows q B s)² > 4σ + M²` on the
  `t`-free `q`-ary lattice; `hgap_indep_t`, `hgap_scale`.
* (B)(i) `hgap_iff_march`, `hgap_iff_cert`: `hgap` holds exactly when the march on
  `qRows q B s` with budget `4σ + M²` returns `none`.
* (B)(ii) `hgap_iff_residue`: for `q > 0`, `hgap` holds exactly when `4σ + M² < q²`
  (if `B` is nonempty) and every nonzero `z` with `‖z‖² ≤ 4σ + M²` has
  `‖z‖² + Σ_j cres(q, ⟨b_j, z⟩)² > 4σ + M²`.
* (C) `moduleLWE_readout_scaled_cert`, `moduleLWE_readout_scaled_residue`,
  `moduleLWE_readout_cert`: the readouts with `hgap` discharged.
* (D) `hgap_false_inst3`, `readout_scaled_needs_hgap`: `hgap` is false for
  `q = 3`, `B = [[1]]`, and the scaled readout then returns a different vector.

Author: Gregory Disney-Leugers, Encryptid Systems.
-/

namespace March

/-! ## Back-substitution through the secret and error blocks -/

theorem sol_nil_iff (v y : List Int) : Sol [] v y ↔ v = [] ∧ y = [] := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Sol.nil

theorem sol_homOf_iff (M : Nat) (hM : (M : Int) ≠ 0) (v y : List Int) :
    Sol [homRowOf M] v y ↔ ∃ c, v = [(M : Int) * c] ∧ y = [c] := by
  constructor
  · intro h
    cases h with
    | cons tail _ heq =>
        cases tail
        simp [homRowOf, dot, Int.sub_zero] at heq
        exact ⟨_, by rw [heq], rfl⟩
  · rintro ⟨c, rfl, rfl⟩
    apply Sol.cons Sol.nil hM
    simp [homRowOf, dot, Int.sub_zero]

/-- A secret row has diagonal `1` and a zero lower part, so it copies its coordinate. -/
theorem sol_secret_iff (post : List Row) :
    ∀ (s v y : List Int), Sol (secretBlock s ++ post) v y ↔
      ∃ z v' y', v = z ++ v' ∧ y = z ++ y' ∧ z.length = s.length ∧ Sol post v' y' := by
  intro s
  induction s with
  | nil =>
      intro v y
      constructor
      · intro h
        exact ⟨[], v, y, rfl, rfl, rfl, by simpa [secretBlock] using h⟩
      · rintro ⟨z, v', y', rfl, rfl, hz, h⟩
        have : z = [] := List.eq_nil_of_length_eq_zero (by simpa using hz)
        subst this
        simpa [secretBlock] using h
  | cons x xs ih =>
      intro v y
      rw [secretBlock, List.cons_append]
      constructor
      · intro h
        cases h with
        | @cons r rs v0 vs y0 ys tail _ heq =>
            rw [dot_rep_zero, Int.sub_zero, Int.one_mul] at heq
            rcases (ih vs ys).mp tail with ⟨z, v', y', hv, hy, hz, hpost⟩
            refine ⟨v0 :: z, v', y', by rw [hv, List.cons_append], ?_,
              by simp [hz], hpost⟩
            rw [hy, heq, List.cons_append]
      · rintro ⟨z, v', y', rfl, rfl, hz, hpost⟩
        cases z with
        | nil => simp at hz
        | cons z0 zs =>
            have hzs : zs.length = xs.length := by simpa using hz
            rw [List.cons_append, List.cons_append]
            refine Sol.cons ((ih _ _).mpr ⟨zs, v', y', rfl, rfl, hzs, hpost⟩) ?_ ?_
            · change (1 : Int) ≠ 0
              decide
            · rw [dot_rep_zero, Int.sub_zero, Int.one_mul]

/-- The congruence carried by the error rows, with the multiples `kk` named. -/
def ERel (q : Int) : List (List Int) → List Int → List Int → List Int → List Int → Prop
  | [], [], [], [], _ => True
  | b :: B, tv :: t, xv :: x, kv :: kk, w =>
      xv - dot (b ++ [-tv]) w = q * kv ∧ ERel q B t x kk w
  | _, _, _, _, _ => False

theorem errorBlock_cons (q : Int) (b : List Int) (B : List (List Int)) (tv : Int)
    (t : List Int) :
    errorBlock q (b :: B) (tv :: t) =
      { diag := q, lower := List.replicate B.length 0 ++ (b ++ [-tv]) } ::
        errorBlock q B t := rfl

/-- An error row has diagonal `q`; its lower part sees only the rows below the error block. -/
theorem sol_error_iff (q : Int) (hq : q ≠ 0) (rest : List Row) :
    ∀ (B : List (List Int)) (t v y : List Int), t.length = B.length →
      (Sol (errorBlock q B t ++ rest) v y ↔
        ∃ x kk v' y', v = x ++ v' ∧ y = kk ++ y' ∧ kk.length = B.length ∧
          Sol rest v' y' ∧ ERel q B t x kk y') := by
  intro B
  induction B with
  | nil =>
      intro t v y ht
      have : t = [] := List.eq_nil_of_length_eq_zero (by simpa using ht)
      subst this
      constructor
      · intro h
        exact ⟨[], [], v, y, rfl, rfl, rfl, by simpa [errorBlock] using h, by
          simp [ERel]⟩
      · rintro ⟨x, kk, v', y', rfl, rfl, hk, h, hrel⟩
        cases x with
        | cons => simp [ERel] at hrel
        | nil =>
            cases kk with
            | cons => simp at hk
            | nil => simpa [errorBlock] using h
  | cons b B ih =>
      intro t v y ht
      cases t with
      | nil => simp at ht
      | cons tv t =>
          have ht' : t.length = B.length := by simpa using ht
          rw [errorBlock_cons, List.cons_append]
          constructor
          · intro h
            cases h with
            | @cons r rs v0 vs y0 ys tail _ heq =>
                rcases (ih t vs ys ht').mp tail with ⟨x, kk, v', y', hv, hy, hk, hrest, hrel⟩
                have hlenz : (List.replicate B.length (0 : Int)).length = kk.length := by
                  simp [hk]
                rw [hy, dot_append _ _ _ _ hlenz, dot_rep_zero, Int.zero_add] at heq
                exact ⟨v0 :: x, y0 :: kk, v', y', by rw [hv, List.cons_append],
                  by rw [hy, List.cons_append], by simp [hk], hrest, heq, hrel⟩
          · rintro ⟨x, kk, v', y', rfl, rfl, hk, hrest, hrel⟩
            cases x with
            | nil => simp [ERel] at hrel
            | cons xv x =>
                cases kk with
                | nil => simp [ERel] at hrel
                | cons kv kk =>
                    rcases hrel with ⟨hrow, hrel⟩
                    have hk' : kk.length = B.length := by simpa using hk
                    rw [List.cons_append, List.cons_append]
                    refine Sol.cons ((ih t _ _ ht').mpr
                      ⟨x, kk, v', y', rfl, rfl, hk', hrest, hrel⟩) hq ?_
                    have hlenz : (List.replicate B.length (0 : Int)).length = kk.length := by
                      simp [hk']
                    rw [dot_append _ _ _ _ hlenz, dot_rep_zero, Int.zero_add]
                    exact hrow

/-- The `q`-ary relation: row by row, `x_j - ⟨b_j, z⟩ ∈ q ℤ`. -/
def QRel (q : Int) : List (List Int) → List Int → List Int → Prop
  | [], [], _ => True
  | b :: B, xv :: x, z => (∃ k, xv - dot b z = q * k) ∧ QRel q B x z
  | _, _, _ => False

theorem qRel_length (q : Int) : ∀ B x z, QRel q B x z → x.length = B.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [QRel] at h
  | _ :: _, [], _, h => by simp [QRel] at h
  | _ :: B, _ :: x, z, h => by
      simp only [List.length_cons]
      exact congrArg (· + 1) (qRel_length q B x z h.2)

theorem eRel_qRel (q : Int) (w z : List Int) :
    ∀ (B : List (List Int)) (t x : List Int), t.length = B.length →
      (∀ b, b ∈ B → ∀ tv : Int, dot (b ++ [-tv]) w = dot b z) →
      ((∃ kk, ERel q B t x kk w) ↔ QRel q B x z) := by
  intro B
  induction B with
  | nil =>
      intro t x ht _
      have : t = [] := List.eq_nil_of_length_eq_zero (by simpa using ht)
      subst this
      cases x with
      | nil => exact ⟨fun _ => trivial, fun _ => ⟨[], trivial⟩⟩
      | cons =>
          constructor
          · rintro ⟨kk, h⟩
            cases kk <;> simp [ERel] at h
          · intro h
            simp [QRel] at h
  | cons b B ih =>
      intro t x ht hw
      cases t with
      | nil => simp at ht
      | cons tv t =>
          have ht' : t.length = B.length := by simpa using ht
          have hw' : ∀ c, c ∈ B → ∀ tv : Int, dot (c ++ [-tv]) w = dot c z :=
            fun c hc => hw c (List.mem_cons_of_mem b hc)
          have hb := hw b List.mem_cons_self tv
          cases x with
          | nil =>
              constructor
              · rintro ⟨kk, h⟩
                cases kk <;> simp [ERel] at h
              · intro h
                simp [QRel] at h
          | cons xv x =>
              constructor
              · rintro ⟨kk, h⟩
                cases kk with
                | nil => simp [ERel] at h
                | cons kv kk =>
                    rcases h with ⟨hrow, hrest⟩
                    rw [hb] at hrow
                    exact ⟨⟨kv, hrow⟩, (ih t x ht' hw').mp ⟨kk, hrest⟩⟩
              · rintro ⟨⟨kv, hrow⟩, hrest⟩
                rcases (ih t x ht' hw').mpr hrest with ⟨kk, hkk⟩
                refine ⟨kv :: kk, ?_, hkk⟩
                rw [hb]
                exact hrow

theorem eRel_klen (q : Int) :
    ∀ (B : List (List Int)) (t x kk w : List Int), t.length = B.length →
      ERel q B t x kk w → kk.length = B.length
  | [], [], [], [], _, _, _ => rfl
  | b :: B, tv :: t, xv :: x, kv :: kk, w, ht, h => by
      simp only [List.length_cons]
      exact congrArg (· + 1) (eRel_klen q B t x kk w (by simpa using ht) h.2)
  | [], _ :: _, _, _, _, ht, _ => by simp at ht
  | _ :: _, [], _, _, _, ht, _ => by simp at ht
  | [], [], _ :: _, _, _, _, h => by simp [ERel] at h
  | [], [], [], _ :: _, _, _, h => by simp [ERel] at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [ERel] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [ERel] at h

theorem dot_snoc_zero (b z : List Int) (d : Int) (h : b.length = z.length) :
    dot (b ++ [d]) (z ++ [0]) = dot b z := by
  rw [dot_append _ _ _ _ h]
  simp [dot]

theorem dot_snoc_nil (b z : List Int) (d : Int) (h : b.length = z.length) :
    dot (b ++ [d]) z = dot b z := by
  have := dot_append b [d] z [] h
  simp only [List.append_nil] at this
  rw [this]
  simp [dot]

theorem snoc_last_eq {a b : List Int} {x y : Int} (h : a ++ [x] = b ++ [y]) :
    a = b ∧ x = y := by
  have h2 := List.append_inj' h rfl
  exact ⟨h2.1, by simpa using h2.2⟩

/-! ## (A) The vectors ending in `0` form the `q`-ary lattice -/

/-- The full basis without its homogenizing row. -/
def gapRows (q : Int) (B : List (List Int)) (t s : List Int) : List Row :=
  errorBlock q B t ++ secretBlock s

/-- Lattice vectors of the basis without its homogenizing row are exactly the
pairs `(x, z)` with `x_j ≡ ⟨b_j, z⟩ (mod q)`. -/
theorem inLat_gapRows_iff (q : Int) (hq : q ≠ 0) (B : List (List Int)) (t s : List Int)
    (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length) (w : List Int) :
    InLat (gapRows q B t s) w ↔
      ∃ x z, w = x ++ z ∧ z.length = s.length ∧ QRel q B x z := by
  constructor
  · rintro ⟨y, h⟩
    rcases (sol_error_iff q hq (secretBlock s) B t w y ht).mp h with
      ⟨x, kk, v', y', hv, _hy, _hk, hrest, hrel⟩
    rcases (sol_secret_iff [] s v' y').mp (by simpa using hrest) with
      ⟨z, v'', y'', hv', hy', hz, hnil⟩
    rcases (sol_nil_iff _ _).mp hnil with ⟨rfl, rfl⟩
    simp only [List.append_nil] at hv' hy'
    rw [hy'] at hrel
    rw [hv'] at hv
    refine ⟨x, z, hv, hz, (eRel_qRel q z z B t x ht ?_).mp ⟨kk, hrel⟩⟩
    intro b hb tv
    exact dot_snoc_nil b z (-tv) (by rw [hlen b hb, hz])
  · rintro ⟨x, z, rfl, hz, hq'⟩
    rcases (eRel_qRel q z z B t x ht (fun b hb tv =>
      dot_snoc_nil b z (-tv) (by rw [hlen b hb, hz]))).mpr hq' with ⟨kk, hkk⟩
    refine ⟨kk ++ z, (sol_error_iff q hq (secretBlock s) B t _ _ ht).mpr
      ⟨x, kk, z, z, rfl, rfl, ?_, ?_, hkk⟩⟩
    · exact eRel_klen q B t x kk z ht hkk
    · have := (sol_secret_iff [] s z z).mpr ⟨z, [], [], by simp, by simp, hz, Sol.nil⟩
      simpa using this

/-- (A) A lattice vector of `mlweRowsM M q B t s` ends in `0` exactly when it is
`x ++ z ++ [0]` with `x_j ≡ ⟨b_j, z⟩ (mod q)` for every error row. The vector `t`
and the scale `M` do not appear on the right. -/
theorem endsZero_iff (M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s : List Int)
    (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length) (u : List Int) :
    (InLat (mlweRowsM M q B t s) u ∧ endsWith u 0) ↔
      ∃ x z, u = x ++ z ++ [0] ∧ z.length = s.length ∧ QRel q B x z := by
  have hMint : (M : Int) ≠ 0 := by
    intro h0
    have : M = 0 := Int.ofNat_eq_zero.mp h0
    omega
  have hrows : mlweRowsM M q B t s = errorBlock q B t ++ (secretBlock s ++ [homRowOf M]) := by
    simp [mlweRowsM, List.append_assoc]
  constructor
  · rintro ⟨⟨y, h⟩, ⟨front, hfront⟩⟩
    rw [hrows] at h
    rcases (sol_error_iff q hq _ B t u y ht).mp h with
      ⟨x, kk, v', y', hv, _hy, _hk, hrest, hrel⟩
    rcases (sol_secret_iff [homRowOf M] s v' y').mp hrest with
      ⟨z, v'', y'', hv', hy', hz, hhom⟩
    rcases (sol_homOf_iff M hMint _ _).mp hhom with ⟨c, rfl, rfl⟩
    have hc : (M : Int) * c = 0 := by
      rw [hv, hv', ← List.append_assoc] at hfront
      exact (snoc_last_eq hfront).2
    have hc0 : c = 0 := by
      rcases Int.mul_eq_zero.mp hc with h | h
      · exact absurd h hMint
      · exact h
    subst hc0
    rw [Int.mul_zero] at hv'
    rw [hy'] at hrel
    refine ⟨x, z, by rw [hv, hv', List.append_assoc], hz,
      (eRel_qRel q (z ++ [0]) z B t x ht ?_).mp ⟨kk, hrel⟩⟩
    intro b hb tv
    exact dot_snoc_zero b z (-tv) (by rw [hlen b hb, hz])
  · rintro ⟨x, z, rfl, hz, hqr⟩
    refine ⟨?_, ⟨x ++ z, rfl⟩⟩
    rcases (eRel_qRel q (z ++ [0]) z B t x ht (fun b hb tv =>
      dot_snoc_zero b z (-tv) (by rw [hlen b hb, hz]))).mpr hqr with ⟨kk, hkk⟩
    refine ⟨kk ++ (z ++ [0]), ?_⟩
    rw [hrows, List.append_assoc]
    refine (sol_error_iff q hq _ B t _ _ ht).mpr
      ⟨x, kk, z ++ [0], z ++ [0], rfl, rfl, eRel_klen q B t x kk _ ht hkk, ?_, hkk⟩
    refine (sol_secret_iff [homRowOf M] s _ _).mpr ⟨z, [0], [0], rfl, rfl, hz, ?_⟩
    exact (sol_homOf_iff M hMint _ _).mpr ⟨0, by rw [Int.mul_zero], rfl⟩

/-- The `t`-free `q`-ary basis: error rows with diagonal `q`, secret rows with diagonal `1`. -/
def qRows (q : Int) (B : List (List Int)) (s : List Int) : List Row :=
  gapRows q B (List.replicate B.length 0) s

/-- (A) The vectors ending in `0` are `w ++ [0]` with `w` in the `q`-ary lattice `qRows`. -/
theorem endsZero_iff_qRows (M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s : List Int)
    (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length) (u : List Int) :
    (InLat (mlweRowsM M q B t s) u ∧ endsWith u 0) ↔
      ∃ w, u = w ++ [0] ∧ InLat (qRows q B s) w := by
  rw [endsZero_iff M hM q hq B t s ht hlen u]
  have hr : (List.replicate B.length (0 : Int)).length = B.length := by simp
  constructor
  · rintro ⟨x, z, rfl, hz, hqr⟩
    exact ⟨x ++ z, rfl, (inLat_gapRows_iff q hq B _ s hr hlen _).mpr ⟨x, z, rfl, hz, hqr⟩⟩
  · rintro ⟨w, rfl, hw⟩
    rcases (inLat_gapRows_iff q hq B _ s hr hlen w).mp hw with ⟨x, z, rfl, hz, hqr⟩
    exact ⟨x, z, rfl, hz, hqr⟩

/-- The hypothesis `hgap`, verbatim. -/
def HGap (M : Nat) (q : Int) (B : List (List Int)) (t s e : List Int) : Prop :=
  ∀ u, InLat (mlweRowsM M q B t s) u → endsWith u 0 → 0 < sqSum u →
    4 * (sqSum e + sqSum s) + M * M < sqSum u

/-- Every positive lattice vector of `rows` is longer than `R`. -/
def GapAbove (rows : List Row) (R : Nat) : Prop :=
  ∀ w, InLat rows w → 0 < sqSum w → R < sqSum w

theorem sqSum_snoc_zero (w : List Int) : sqSum (w ++ [0]) = sqSum w := by
  rw [sqSum_append_eq]
  simp [sqSum]

/-- (A) `hgap` is the minimum-distance bound `λ₁(qRows q B s)² > 4(‖e‖² + ‖s‖²) + M²`
on the `q`-ary lattice. -/
theorem hgap_iff_gapAbove (M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e : List Int)
    (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length) :
    HGap M q B t s e ↔ GapAbove (qRows q B s) (4 * (sqSum e + sqSum s) + M * M) := by
  constructor
  · intro h w hw hp
    have hu := (endsZero_iff_qRows M hM q hq B t s ht hlen (w ++ [0])).mpr ⟨w, rfl, hw⟩
    have := h (w ++ [0]) hu.1 hu.2 (by rw [sqSum_snoc_zero]; exact hp)
    rwa [sqSum_snoc_zero] at this
  · intro h u hu hend hp
    rcases (endsZero_iff_qRows M hM q hq B t s ht hlen u).mp ⟨hu, hend⟩ with ⟨w, rfl, hw⟩
    rw [sqSum_snoc_zero] at hp ⊢
    exact h w hw hp

/-- (A) `hgap` does not depend on `t`. -/
theorem hgap_indep_t (M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t t' s e : List Int)
    (ht : t.length = B.length) (ht' : t'.length = B.length)
    (hlen : ∀ b, b ∈ B → b.length = s.length) :
    HGap M q B t s e ↔ HGap M q B t' s e := by
  rw [hgap_iff_gapAbove M hM q hq B t s e ht hlen,
    hgap_iff_gapAbove M hM q hq B t' s e ht' hlen]

/-- (A) `M` enters `hgap` only through the bound `4σ + M²`: two scales with the same bound
give the same hypothesis, and the lattice side is the same for every positive `M`. -/
theorem hgap_scale (M M' : Nat) (hM : 0 < M) (hM' : 0 < M') (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e e' : List Int)
    (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length)
    (hR : 4 * (sqSum e + sqSum s) + M * M = 4 * (sqSum e' + sqSum s) + M' * M') :
    HGap M q B t s e ↔ HGap M' q B t s e' := by
  rw [hgap_iff_gapAbove M hM q hq B t s e ht hlen,
    hgap_iff_gapAbove M' hM' q hq B t s e' ht hlen, hR]

/-! ## (B)(i) `hgap` is a run of the march -/

theorem firstSome_none (slot : Nat → Option (List Int)) :
    ∀ (fuel μ : Nat), firstSome slot μ fuel = none →
      ∀ k u, μ ≤ k → k < μ + fuel → slot k = some u → ¬ 0 < sqSum u := by
  intro fuel
  induction fuel with
  | zero => intro μ _ k u h1 h2; omega
  | succ fuel ih =>
      intro μ h k u hk1 hk2 hslot
      rw [firstSome] at h
      by_cases hkμ : k = μ
      · subst hkμ
        rw [hslot] at h
        intro hp
        change (if 0 < sqSum u then some u else firstSome slot (k + 1) fuel) = none at h
        rw [ite_eq_left hp] at h
        cases h
      · have hrest : firstSome slot (μ + 1) fuel = none := by
          cases hs : slot μ with
          | none => rw [hs] at h; exact h
          | some w =>
              rw [hs] at h
              change (if 0 < sqSum w then some w else firstSome slot (μ + 1) fuel) = none at h
              by_cases hw : 0 < sqSum w
              · rw [ite_eq_left hw] at h; cases h
              · rw [ite_eq_right hw] at h; exact h
        exact ih (μ + 1) hrest k u (by omega) (by omega) hslot

/-- (B)(i) A lattice has no positive vector of squared length at most `R` exactly when the
march with budget `R` returns `none`. -/
theorem gapAbove_iff_march (rows : List Row) (R : Nat) :
    GapAbove rows R ↔ firstSome (marchSlot rows R) 0 (R + 1) = none := by
  constructor
  · intro h
    cases hf : firstSome (marchSlot rows R) 0 (R + 1) with
    | none => rfl
    | some v =>
        rcases firstSome_slot _ 0 (R + 1) v hf with ⟨k, _, hk, hslot, hp⟩
        rcases marchSlot_key rows R k v hslot with ⟨hsq, hlat, _⟩
        have := h v hlat hp
        omega
  · intro h w hw hp
    refine Nat.lt_of_not_le (fun hle => ?_)
    rcases marchSlot_cover rows R w hw hp hle with ⟨u, hu, hpu⟩
    exact firstSome_none _ (R + 1) 0 h (sqSum w) u (Nat.zero_le _) (by omega) hu hpu

/-- The decidable certificate: the march on the `q`-ary basis with budget
`4σ + M²` finds nothing. -/
def hgapCert (M : Nat) (q : Int) (B : List (List Int)) (s e : List Int) : Bool :=
  (firstSome (marchSlot (qRows q B s) (4 * (sqSum e + sqSum s) + M * M)) 0
    (4 * (sqSum e + sqSum s) + M * M + 1)).isNone

/-- (B)(i) `hgap` holds exactly when the march on the `t`-free `q`-ary basis, with budget
`4(‖e‖² + ‖s‖²) + M²`, returns `none`. -/
theorem hgap_iff_march (M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e : List Int)
    (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length) :
    HGap M q B t s e ↔
      firstSome (marchSlot (qRows q B s) (4 * (sqSum e + sqSum s) + M * M)) 0
        (4 * (sqSum e + sqSum s) + M * M + 1) = none := by
  rw [hgap_iff_gapAbove M hM q hq B t s e ht hlen, gapAbove_iff_march]

theorem hgap_iff_cert (M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e : List Int)
    (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length) :
    HGap M q B t s e ↔ hgapCert M q B s e = true := by
  rw [hgap_iff_march M hM q hq B t s e ht hlen, hgapCert, Option.isNone_iff_eq_none]

/-! ## (B)(ii) The residue condition on `q` and `B` -/

/-- The least absolute value in the class of `a` modulo `q`. -/
def cres (q a : Int) : Nat := min (a % q).natAbs (q - a % q).natAbs

/-- Squared residue length of `B z`: `Σ_j cres(q, ⟨b_j, z⟩)²`. -/
def resNorm (q : Int) : List (List Int) → List Int → Nat
  | [], _ => 0
  | b :: B, z => cres q (dot b z) * cres q (dot b z) + resNorm q B z

theorem cres_le (q : Int) (hq : 0 < q) (x a k : Int) (h : x - a = q * k) :
    cres q a ≤ x.natAbs := by
  have hxa : x = a + q * k := by omega
  have hmod : x % q = a % q := by rw [hxa, Int.add_mul_emod_self_left]
  unfold cres
  rw [← hmod]
  have hdec := Int.mul_ediv_add_emod x q
  have h0 := Int.emod_nonneg x (Int.ne_of_gt hq)
  have h1 := Int.emod_lt_of_pos x hq
  generalize x % q = r at hdec h0 h1 ⊢
  generalize x / q = m at hdec
  rcases Int.lt_trichotomy m 0 with hm | hm | hm
  · have : 0 ≤ q * (-m - 1) := Int.mul_nonneg (Int.le_of_lt hq) (by omega)
    have : q * (-m - 1) = -(q * m) - q := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
    omega
  · subst hm
    rw [Int.mul_zero] at hdec
    omega
  · have : 0 ≤ q * (m - 1) := Int.mul_nonneg (Int.le_of_lt hq) (by omega)
    have : q * (m - 1) = q * m - q := by rw [Int.mul_sub, Int.mul_one]
    omega

/-- The class of `a` modulo `q` contains a representative of absolute value `cres q a`. -/
theorem cres_attained (q : Int) (hq : 0 < q) (a : Int) :
    ∃ x k, x - a = q * k ∧ x.natAbs = cres q a := by
  have hdec := Int.mul_ediv_add_emod a q
  have h0 := Int.emod_nonneg a (Int.ne_of_gt hq)
  have h1 := Int.emod_lt_of_pos a hq
  unfold cres
  by_cases hle : (a % q).natAbs ≤ (q - a % q).natAbs
  · refine ⟨a % q, -(a / q), ?_, by omega⟩
    rw [Int.mul_neg]
    omega
  · refine ⟨a % q - q, -(a / q) - 1, ?_, by omega⟩
    rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
    omega

theorem resNorm_le (q : Int) (hq : 0 < q) (z : List Int) :
    ∀ B x, QRel q B x z → resNorm q B z ≤ sqSum x
  | [], [], _ => Nat.zero_le _
  | [], _ :: _, h => by simp [QRel] at h
  | _ :: _, [], h => by simp [QRel] at h
  | b :: B, xv :: x, h => by
      rcases h with ⟨⟨k, hk⟩, hrest⟩
      have h1 := cres_le q hq xv (dot b z) k hk
      have h2 := resNorm_le q hq z B x hrest
      simp only [resNorm, sqSum]
      exact Nat.add_le_add (Nat.mul_le_mul h1 h1) h2

theorem resNorm_attained (q : Int) (hq : 0 < q) (z : List Int) :
    ∀ B, ∃ x, QRel q B x z ∧ sqSum x = resNorm q B z
  | [] => ⟨[], trivial, rfl⟩
  | b :: B => by
      rcases cres_attained q hq (dot b z) with ⟨xv, k, hk, habs⟩
      rcases resNorm_attained q hq z B with ⟨x, hx, hsq⟩
      refine ⟨xv :: x, ⟨⟨k, hk⟩, hx⟩, ?_⟩
      simp only [sqSum, resNorm, habs, hsq]

theorem sqSum_eq_zero_dot : ∀ (z b : List Int), sqSum z = 0 → dot b z = 0
  | [], b, _ => by cases b <;> rfl
  | zv :: z, [], _ => rfl
  | zv :: z, bv :: b, h => by
      simp only [sqSum] at h
      have hz : zv.natAbs * zv.natAbs = 0 := by omega
      have hzv : zv = 0 := Int.natAbs_eq_zero.mp (mul_self_eq_zero _ hz)
      have hr : sqSum z = 0 := by omega
      simp only [dot, hzv, Int.mul_zero, Int.zero_add]
      exact sqSum_eq_zero_dot z b hr

theorem qRel_zero_big (q : Int) (z : List Int) (hz : sqSum z = 0) :
    ∀ B x, QRel q B x z → 0 < sqSum x → q.natAbs * q.natAbs ≤ sqSum x
  | [], [], _, hp => by simp [sqSum] at hp
  | [], _ :: _, h, _ => by simp [QRel] at h
  | _ :: _, [], h, _ => by simp [QRel] at h
  | b :: B, xv :: x, h, hp => by
      rcases h with ⟨⟨k, hk⟩, hrest⟩
      rw [sqSum_eq_zero_dot z b hz, Int.sub_zero] at hk
      simp only [sqSum]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Int.mul_zero] at hk
        subst hk
        simp only [sqSum, Int.natAbs_zero, Nat.zero_mul, Nat.zero_add] at hp ⊢
        exact qRel_zero_big q z hz B x hrest hp
      · have hle : q.natAbs ≤ xv.natAbs := by
          rw [hk, Int.natAbs_mul]
          exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hk0)
        exact Nat.le_trans (Nat.mul_le_mul hle hle) (Nat.le_add_right _ _)

theorem qRel_qvec (q : Int) (z : List Int) (hz : sqSum z = 0) (b : List Int)
    (B : List (List Int)) :
    QRel q (b :: B) (q :: List.replicate B.length 0) z := by
  refine ⟨⟨1, by rw [sqSum_eq_zero_dot z b hz, Int.sub_zero, Int.mul_one]⟩, ?_⟩
  clear b
  induction B with
  | nil => trivial
  | cons c B ih =>
      refine ⟨⟨0, by rw [sqSum_eq_zero_dot z c hz, Int.sub_zero, Int.mul_zero]⟩, ih⟩

theorem sqSum_rep_zero : ∀ n, sqSum (List.replicate n (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ]
      simp only [sqSum, Int.natAbs_zero, Nat.zero_mul, Nat.zero_add]
      exact sqSum_rep_zero n

/-- (B)(ii) The residue condition: every error row forces squared length `q²`, and every
nonzero secret part `z` of squared length at most `R` has
`‖z‖² + Σ_j cres(q, ⟨b_j, z⟩)² > R`. -/
def ResidueGap (q : Int) (B : List (List Int)) (s : List Int) (R : Nat) : Prop :=
  (B ≠ [] → R < q.natAbs * q.natAbs) ∧
    ∀ z : List Int, z.length = s.length → 0 < sqSum z → sqSum z ≤ R →
      R < sqSum z + resNorm q B z

/-- (B)(ii) For `q > 0` the minimum-distance bound on the `q`-ary lattice is exactly the
residue condition. The search runs over the secret coordinates alone. -/
theorem gapAbove_iff_residue (q : Int) (hq : 0 < q) (B : List (List Int)) (s : List Int)
    (hlen : ∀ b, b ∈ B → b.length = s.length) (R : Nat) :
    GapAbove (qRows q B s) R ↔ ResidueGap q B s R := by
  have hq0 : q ≠ 0 := Int.ne_of_gt hq
  have hr : (List.replicate B.length (0 : Int)).length = B.length := by simp
  have hiff := inLat_gapRows_iff q hq0 B _ s hr hlen
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hB
      cases B with
      | nil => exact absurd rfl hB
      | cons b B =>
          let z := List.replicate s.length (0 : Int)
          have hz : sqSum z = 0 := sqSum_rep_zero _
          have hw := (hiff (((q :: List.replicate B.length 0)) ++ z)).mpr
            ⟨_, z, rfl, by simp [z], qRel_qvec q z hz b B⟩
          have hsq : sqSum ((q :: List.replicate B.length 0) ++ z) = q.natAbs * q.natAbs := by
            rw [sqSum_append_eq, hz]
            simp only [sqSum, sqSum_rep_zero, Nat.add_zero]
          have hpos : 0 < q.natAbs * q.natAbs :=
            Nat.mul_pos (Int.natAbs_pos.mpr hq0) (Int.natAbs_pos.mpr hq0)
          have := h _ hw (by rw [hsq]; exact hpos)
          rwa [hsq] at this
    · intro z hz hp _
      rcases resNorm_attained q hq z B with ⟨x, hx, hsq⟩
      have hw := (hiff (x ++ z)).mpr ⟨x, z, rfl, hz, hx⟩
      have := h _ hw (by rw [sqSum_append_eq]; omega)
      rw [sqSum_append_eq, hsq] at this
      omega
  · rintro ⟨hqbig, hres⟩ w hw hp
    rcases (hiff w).mp hw with ⟨x, z, rfl, hz, hx⟩
    rw [sqSum_append_eq] at hp ⊢
    by_cases hz0 : sqSum z = 0
    · have hxp : 0 < sqSum x := by omega
      have hB : B ≠ [] := by
        intro hB
        subst hB
        cases x with
        | nil => simp [sqSum] at hxp
        | cons => simp [QRel] at hx
      have := qRel_zero_big q z hz0 B x hx hxp
      have := hqbig hB
      omega
    · by_cases hzR : sqSum z ≤ R
      · have := hres z hz (by omega) hzR
        have := resNorm_le q hq z B x hx
        omega
      · omega

/-- (B)(ii) `hgap` for `q > 0` is exactly the residue condition with `R = 4σ + M²`. -/
theorem hgap_iff_residue (M : Nat) (hM : 0 < M) (q : Int) (hq : 0 < q)
    (B : List (List Int)) (t s e : List Int)
    (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length) :
    HGap M q B t s e ↔ ResidueGap q B s (4 * (sqSum e + sqSum s) + M * M) := by
  rw [hgap_iff_gapAbove M hM q (Int.ne_of_gt hq) B t s e ht hlen,
    gapAbove_iff_residue q hq B s hlen]

/-- Decidable residue certificate over the ball of secret parts. -/
def residueCert (q : Int) (B : List (List Int)) (s : List Int) (R : Nat) : Bool :=
  (B.isEmpty || decide (R < q.natAbs * q.natAbs)) &&
    (ballVecs s.length R).all
      (fun z => decide (sqSum z = 0) || decide (R < sqSum z + resNorm q B z))

theorem residueGap_of_cert (q : Int) (B : List (List Int)) (s : List Int) (R : Nat)
    (h : residueCert q B s R = true) : ResidueGap q B s R := by
  unfold residueCert at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro hB
    cases B with
    | nil => exact absurd rfl hB
    | cons => simpa using h1
  · intro z hz hp hzR
    have := h2 z (mem_ballVecs s.length R z hz hzR)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega

/-! ## (C) The readout with `hgap` discharged -/

theorem allBal_tlen (q : Int) (s : List Int) :
    ∀ B t e k, AllBal q B s t e k → t.length = B.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, e, k, h => by cases e <;> cases k <;> simp [AllBal] at h
  | _ :: _, [], e, k, h => by cases e <;> cases k <;> simp [AllBal] at h
  | b :: B, tv :: t, e, k, h => by
      cases e with
      | nil => simp [AllBal] at h
      | cons ev e =>
          cases k with
          | nil => simp [AllBal] at h
          | cons kv k =>
              simp only [List.length_cons]
              exact congrArg (· + 1) (allBal_tlen q s B t e k h.2)

/-- (C) `moduleLWE_readout_scaled` with `hgap` replaced by the march certificate on the
`t`-free `q`-ary basis, budget `R = 4σ + (σ + 1)²`. -/
theorem moduleLWE_readout_scaled_cert (k S : Nat) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e kvec : List Int)
    (hbal : AllBal q B s t e kvec)
    (hlen : ∀ b, b ∈ B → b.length = s.length)
    (hD : 2 ≤ (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length)
    (hSk : S ≤ bitLen (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length ^ k)
    (hsq : sqSum e + sqSum s +
        (sqSum e + sqSum s + 1) * (sqSum e + sqSum s + 1) ≤ S)
    (hcert : firstSome (marchSlot (qRows q B s)
        (4 * (sqSum e + sqSum s) + (sqSum e + sqSum s + 1) * (sqSum e + sqSum s + 1))) 0
        (4 * (sqSum e + sqSum s) + (sqSum e + sqSum s + 1) * (sqSum e + sqSum s + 1) + 1)
        = none)
    (v : List Int)
    (hv : firstSome (marchSlot (mlweRowsM (sqSum e + sqSum s + 1) q B t s) S)
        0 (S + 1) = some v) :
    (v = mlweVecM (sqSum e + sqSum s + 1) e s ∨
        v = negList (mlweVecM (sqSum e + sqSum s + 1) e s)) ∧
      marchTime (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length S ≤
        2 ^ (bitLen (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length ^ (2 * k + 6)) := by
  have ht := allBal_tlen q s B t e kvec hbal
  have hgap := (hgap_iff_march (sqSum e + sqSum s + 1) (by omega) q hq B t s e ht hlen).mpr hcert
  exact moduleLWE_readout_scaled k S q hq B t s e kvec hbal hlen hD hSk hsq hgap v hv

/-- (C) `moduleLWE_readout_scaled` with `hgap` replaced by the residue condition (`q > 0`). -/
theorem moduleLWE_readout_scaled_residue (k S : Nat) (q : Int) (hq : 0 < q)
    (B : List (List Int)) (t s e kvec : List Int)
    (hbal : AllBal q B s t e kvec)
    (hlen : ∀ b, b ∈ B → b.length = s.length)
    (hD : 2 ≤ (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length)
    (hSk : S ≤ bitLen (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length ^ k)
    (hsq : sqSum e + sqSum s +
        (sqSum e + sqSum s + 1) * (sqSum e + sqSum s + 1) ≤ S)
    (hres : ResidueGap q B s
        (4 * (sqSum e + sqSum s) + (sqSum e + sqSum s + 1) * (sqSum e + sqSum s + 1)))
    (v : List Int)
    (hv : firstSome (marchSlot (mlweRowsM (sqSum e + sqSum s + 1) q B t s) S)
        0 (S + 1) = some v) :
    (v = mlweVecM (sqSum e + sqSum s + 1) e s ∨
        v = negList (mlweVecM (sqSum e + sqSum s + 1) e s)) ∧
      marchTime (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length S ≤
        2 ^ (bitLen (mlweRowsM (sqSum e + sqSum s + 1) q B t s).length ^ (2 * k + 6)) := by
  have ht := allBal_tlen q s B t e kvec hbal
  have hgap := (hgap_iff_residue (sqSum e + sqSum s + 1) (by omega) q hq B t s e ht hlen).mpr hres
  exact moduleLWE_readout_scaled k S q (Int.ne_of_gt hq) B t s e kvec hbal hlen hD hSk hsq
    hgap v hv

/-- (C) `moduleLWE_readout` (scale `M`) with `hgap` replaced by the march certificate. -/
theorem moduleLWE_readout_cert (k S M : Nat) (hM : 0 < M) (q : Int) (hq : q ≠ 0)
    (B : List (List Int)) (t s e kvec : List Int)
    (hbal : AllBal q B s t e kvec)
    (hlen : ∀ b, b ∈ B → b.length = s.length)
    (hD : 2 ≤ (mlweRowsM M q B t s).length)
    (hSk : S ≤ bitLen (mlweRowsM M q B t s).length ^ k)
    (hsq : sqSum e + sqSum s + M * M ≤ S)
    (hScale : sqSum e + sqSum s + M * M < 4 * M * M)
    (hcert : hgapCert M q B s e = true)
    (v : List Int)
    (hv : firstSome (marchSlot (mlweRowsM M q B t s) S) 0 (S + 1) = some v) :
    (v = mlweVecM M e s ∨ v = negList (mlweVecM M e s)) ∧
      marchTime (mlweRowsM M q B t s).length S ≤
        2 ^ (bitLen (mlweRowsM M q B t s).length ^ (2 * k + 6)) := by
  have ht := allBal_tlen q s B t e kvec hbal
  exact moduleLWE_readout k S M hM q hq B t s e kvec hbal hlen hD hSk hsq hScale
    ((hgap_iff_cert M hM q hq B t s e ht hlen).mpr hcert) v hv

/-- A necessary condition: on the scaled readout with at least one error row, `hgap` forces
`‖e‖² + ‖s‖² + 1 < q`. -/
theorem hgap_scaled_needs_q (q : Int) (hq : 0 < q) (B : List (List Int)) (hB : B ≠ [])
    (t s e : List Int) (ht : t.length = B.length) (hlen : ∀ b, b ∈ B → b.length = s.length)
    (h : HGap (sqSum e + sqSum s + 1) q B t s e) :
    sqSum e + sqSum s + 1 < q.natAbs := by
  have h1 := ((hgap_iff_residue _ (by omega) q hq B t s e ht hlen).mp h).1 hB
  refine Nat.lt_of_not_le (fun hle => ?_)
  have := Nat.mul_le_mul hle hle
  omega

/-! ## Kernel evaluation of the march

`ballVecs` is compiled by well-founded recursion, so the kernel does not unfold it.
`ballVecsS` is the same enumeration by structural recursion; `ballVecsS_eq` proves
the two lists equal, so a certificate evaluated through `ballVecsS` is the march itself. -/

def ballGoF (f : Nat → List (List Int)) (s : Nat) : Nat → List (List Int)
  | 0 => (f s).map (fun xs => (0 : Int) :: xs)
  | t + 1 =>
      if (t + 1) * (t + 1) ≤ s then
        ballGoF f s t ++
          ((f (s - (t + 1) * (t + 1))).map (fun xs => Int.ofNat (t + 1) :: xs)) ++
          ((f (s - (t + 1) * (t + 1))).map (fun xs => -Int.ofNat (t + 1) :: xs))
      else ballGoF f s t

def ballVecsS : Nat → Nat → List (List Int)
  | 0, _ => [[]]
  | n + 1, s => ballGoF (ballVecsS n) s (Nat.sqrt s)

theorem ballVecsS_eq : ∀ n s, ballVecsS n s = ballVecs n s
  | 0, s => by simp [ballVecsS, ballVecs]
  | n + 1, s => by
      have hgo : ∀ fuel, ballGoF (ballVecsS n) s fuel = ballVecs.ballGo n s fuel := by
        intro fuel
        induction fuel with
        | zero =>
            rw [ballGoF, ballVecs.ballGo]
            have := funext (fun s => ballVecsS_eq n s)
            rw [this]
        | succ t ih =>
            rw [ballGoF, ballVecs.ballGo, ih]
            have := funext (fun s => ballVecsS_eq n s)
            rw [this]
      rw [ballVecsS, ballVecs, hgo]

def marchSlotS (rows : List Row) (s k : Nat) : Option (List Int) :=
  scanSlot rows (ballVecsS rows.length s) k

theorem marchSlotS_eq (rows : List Row) (s : Nat) : marchSlotS rows s = marchSlot rows s := by
  funext k
  simp [marchSlotS, marchSlot, ballVecsS_eq]

/-- `hgapCert` through the structural enumeration. -/
def hgapCertS (M : Nat) (q : Int) (B : List (List Int)) (s e : List Int) : Bool :=
  (firstSome (marchSlotS (qRows q B s) (4 * (sqSum e + sqSum s) + M * M)) 0
    (4 * (sqSum e + sqSum s) + M * M + 1)).isNone

theorem hgapCertS_eq (M : Nat) (q : Int) (B : List (List Int)) (s e : List Int) :
    hgapCertS M q B s e = hgapCert M q B s e := by
  simp [hgapCertS, hgapCert, marchSlotS_eq]

def residueCertS (q : Int) (B : List (List Int)) (s : List Int) (R : Nat) : Bool :=
  (B.isEmpty || decide (R < q.natAbs * q.natAbs)) &&
    (ballVecsS s.length R).all
      (fun z => decide (sqSum z = 0) || decide (R < sqSum z + resNorm q B z))

theorem residueCertS_eq (q : Int) (B : List (List Int)) (s : List Int) (R : Nat) :
    residueCertS q B s R = residueCert q B s R := by
  simp [residueCertS, residueCert, ballVecsS_eq]

/-! ## Instances

The positive instance is `q = 11`, `B = [[3]]`, `s = [1]`, `e = [0]`, `t = [3]`,
`k = [0]`, with `σ = 1` and the scaled readout `M = σ + 1 = 2`, `R = 4σ + M² = 8`.
The negative instance is `q = 3`, `B = [[1]]`, `s = [1]`, `e = [0]`, `t = [1]`, `k = [0]`.
All evaluations are kernel reductions (`decide +kernel`). -/

theorem inst11_bal : AllBal 11 [[3]] [1] [3] [0] [0] := ⟨by decide, trivial⟩

theorem inst11_len : ∀ b, b ∈ [[(3 : Int)]] → b.length = [(1 : Int)].length := by
  intro b hb
  simp at hb
  subst hb
  rfl

/-- `hgap` holds for the positive instance, closed by one run of the march certificate. -/
theorem inst11_hgap : HGap 2 11 [[3]] [3] [1] [0] := by
  refine (hgap_iff_cert 2 (by decide) 11 (by decide) [[3]] [3] [1] [0] rfl inst11_len).mpr ?_
  rw [← hgapCertS_eq]
  decide +kernel

/-- The same instance closed through the residue condition. -/
theorem inst11_hgap_residue : HGap 2 11 [[3]] [3] [1] [0] := by
  refine (hgap_iff_residue 2 (by decide) 11 (by decide) [[3]] [3] [1] [0] rfl inst11_len).mpr ?_
  apply residueGap_of_cert
  rw [← residueCertS_eq]
  decide +kernel

/-- The scaled readout on the positive instance with no gap hypothesis left: the march
returns `(-e, s, M) = (0, 1, 2)` or its negative. -/
theorem inst11_readout (v : List Int)
    (hv : firstSome (marchSlot (mlweRowsM 2 11 [[3]] [3] [1]) 5) 0 6 = some v) :
    v = mlweVecM 2 [0] [1] ∨ v = negList (mlweVecM 2 [0] [1]) := by
  have hcert : firstSome (marchSlot (qRows 11 [[3]] [1]) 8) 0 9 = none := by
    rw [← marchSlotS_eq]
    decide +kernel
  exact (moduleLWE_readout_scaled_cert 3 5 11 (by decide) [[3]] [3] [1] [0] [0]
    inst11_bal inst11_len (by decide) (by decide +kernel) (by decide) hcert v hv).1

/-- The march returns that vector on the positive instance. -/
theorem inst11_march :
    firstSome (marchSlot (mlweRowsM 2 11 [[3]] [3] [1]) 5) 0 6 = some (mlweVecM 2 [0] [1]) := by
  rw [← marchSlotS_eq]
  decide +kernel

/-! ## (D) `hgap` is not provable without a condition on `q` and `B` -/

theorem inst3_bal : AllBal 3 [[1]] [1] [1] [0] [0] := ⟨by decide, trivial⟩

theorem inst3_len : ∀ b, b ∈ [[(1 : Int)]] → b.length = [(1 : Int)].length := by
  intro b hb
  simp at hb
  subst hb
  rfl

/-- `(1, 1, 0)` is a lattice vector ending in `0` for every positive scale `M`. -/
theorem inst3_short (M : Nat) (hM : 0 < M) :
    InLat (mlweRowsM M 3 [[1]] [1] [1]) [1, 1, 0] ∧ endsWith [1, 1, 0] 0 := by
  have hw : InLat (qRows 3 [[1]] [1]) [1, 1] :=
    ⟨[0, 1], solve_sol _ _ _ (by decide)⟩
  exact (endsZero_iff_qRows M hM 3 (by decide) [[1]] [1] [1] rfl inst3_len [1, 1, 0]).mpr
    ⟨[1, 1], rfl, hw⟩

/-- (D) For `q = 3`, `B = [[1]]`, `s = [1]`, `e = [0]`, `t = [1]`, `hgap` is false at
every positive scale `M`. -/
theorem hgap_false_inst3 (M : Nat) (hM : 0 < M) : ¬ HGap M 3 [[1]] [1] [1] [0] := by
  intro h
  rcases inst3_short M hM with ⟨hlat, hend⟩
  have := h [1, 1, 0] hlat hend (by decide)
  have h2 : sqSum [(1 : Int), 1, 0] = 2 := by decide
  rw [h2] at this
  have h1 : sqSum [(0 : Int)] + sqSum [(1 : Int)] = 1 := by decide
  rw [h1] at this
  omega

/-- (D) The certificate evaluates to `false` on the negative instance. -/
theorem hgapCert_false_inst3 : hgapCert 2 3 [[1]] [1] [0] = false := by
  rw [← hgapCertS_eq]
  decide +kernel

/-- (D) Without `hgap` the scaled readout is false: the negative instance meets every other
hypothesis of `moduleLWE_readout_scaled` (`M = ‖e‖² + ‖s‖² + 1 = 2`, `S = 5`, `k = 3`),
and the march returns `(1, 1, 0)`, which is neither `(-e, s, M) = (0, 1, 2)` nor its
negative. -/
theorem readout_scaled_needs_hgap :
    AllBal 3 [[1]] [1] [1] [0] [0] ∧
    (∀ b, b ∈ [[(1 : Int)]] → b.length = [(1 : Int)].length) ∧
    2 ≤ (mlweRowsM (sqSum [0] + sqSum [1] + 1) 3 [[1]] [1] [1]).length ∧
    5 ≤ bitLen (mlweRowsM (sqSum [0] + sqSum [1] + 1) 3 [[1]] [1] [1]).length ^ 3 ∧
    sqSum [0] + sqSum [1] + (sqSum [0] + sqSum [1] + 1) * (sqSum [0] + sqSum [1] + 1) ≤ 5 ∧
    ¬ HGap (sqSum [0] + sqSum [1] + 1) 3 [[1]] [1] [1] [0] ∧
    firstSome (marchSlot (mlweRowsM (sqSum [0] + sqSum [1] + 1) 3 [[1]] [1] [1]) 5) 0 6 =
      some [1, 1, 0] ∧
    [1, 1, 0] ≠ mlweVecM (sqSum [0] + sqSum [1] + 1) [0] [1] ∧
    [1, 1, 0] ≠ negList (mlweVecM (sqSum [0] + sqSum [1] + 1) [0] [1]) := by
  refine ⟨inst3_bal, inst3_len, by decide, by decide +kernel, by decide,
    hgap_false_inst3 2 (by decide), ?_, by decide, by decide⟩
  rw [← marchSlotS_eq]
  decide +kernel

end March

#print axioms March.endsZero_iff
#print axioms March.hgap_iff_gapAbove
#print axioms March.hgap_indep_t
#print axioms March.hgap_iff_march
#print axioms March.hgap_iff_residue
#print axioms March.moduleLWE_readout_scaled_cert
#print axioms March.moduleLWE_readout_scaled_residue
#print axioms March.inst11_readout
#print axioms March.readout_scaled_needs_hgap
#print axioms March.hgap_scaled_needs_q
#print axioms March.inst11_hgap_residue
#print axioms March.hgapCert_false_inst3
