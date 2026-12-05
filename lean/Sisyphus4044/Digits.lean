/-
  Sisyphus4044.Digits
  -------------------
  Foundational decimal digit list representation, integer <-> digit round-trip
  lemmas, parity counters, distance `|O - E|`, logarithmic contraction bounds,
  and mod-3 all-odd constructive witnesses.

  Zero external dependencies (pure Lean 4.36.0 Init).
-/

namespace Sisyphus4044

/-- Every element of `w` is a base-10 digit `< 10`. -/
def AllDigits (w : List Nat) : Prop :=
  ∀ d ∈ w, d < 10

/-- `w` is non-empty and its leading digit is in `1..9`. -/
def NoLeadingZero (w : List Nat) : Prop :=
  ∃ d rest, w = d :: rest ∧ 1 ≤ d ∧ d < 10

/-- Base-10 digit list of a natural number without leading zeros, with `dec 0 = [0]`. -/
def dec (n : Nat) : List Nat :=
  if n < 10 then [n] else dec (n / 10) ++ [n % 10]
termination_by n
decreasing_by omega

/-- Fold a decimal digit list into its base-10 natural number value. -/
def fromDigits (w : List Nat) : Nat :=
  w.foldl (fun acc d => acc * 10 + d) 0

/-- Strip leading zeros from a digit list. -/
def stripZeros : List Nat → List Nat
  | 0 :: rest => stripZeros rest
  | w => w

/-- Symmetric distance `|a - b|` on `Nat` without saturating subtraction bugs. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Count of even digits `{0, 2, 4, 6, 8}` in a digit list. -/
def countEven (w : List Nat) : Nat :=
  (w.filter (fun d => d % 2 == 0)).length

/-- Count of odd digits `{1, 3, 5, 7, 9}` in a digit list. -/
def countOdd (w : List Nat) : Nat :=
  (w.filter (fun d => d % 2 == 1)).length

/-- Absolute difference `|O(w) - E(w)|`. -/
def diffEO (w : List Nat) : Nat :=
  natDist (countOdd w) (countEven w)

/-- Positive integers whose decimal representation contains only odd digits. -/
def IsAllOdd (n : Nat) : Prop :=
  1 ≤ n ∧ countEven (dec n) = 0

/-- `k`-fold iteration of an endofunction `f`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-! ## Iteration Helpers -/

@[simp]
theorem iter_zero {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

@[simp]
theorem iter_succ {α : Type} (f : α → α) (k : Nat) (x : α) :
    iter f (k + 1) x = f (iter f k x) := rfl

theorem iter_succ_inner {α : Type} (f : α → α) : ∀ (k : Nat) (x : α),
    iter f (k + 1) x = iter f k (f x)
  | 0, _ => rfl
  | k + 1, x => by
      change f (iter f (k + 1) x) = f (iter f k (f x))
      rw [iter_succ_inner f k x]

theorem iter_add {α : Type} (f : α → α) : ∀ (a b : Nat) (x : α),
    iter f (a + b) x = iter f a (iter f b x)
  | 0, b, x => by simp
  | a + 1, b, x => by
      rw [Nat.add_right_comm, iter_succ, iter_succ, iter_add f a b x]

theorem iter_fixed {α : Type} (f : α → α) {x : α} (hfix : f x = x) :
    ∀ k : Nat, iter f k x = x
  | 0 => rfl
  | k + 1 => by simp [iter_succ, iter_fixed f hfix k, hfix]

/-! ## Basic Properties of `dec` -/

@[simp]
theorem dec_zero : dec 0 = [0] := by
  unfold dec
  simp

theorem dec_lt_ten {n : Nat} (h : n < 10) : dec n = [n] := by
  unfold dec
  simp [h]

theorem dec_ge_ten {n : Nat} (h : 10 ≤ n) : dec n = dec (n / 10) ++ [n % 10] := by
  conv => lhs; unfold dec
  have hnot : ¬ (n < 10) := by omega
  simp [hnot]

theorem dec_ne_nil (n : Nat) : dec n ≠ [] := by
  by_cases h : n < 10
  · rw [dec_lt_ten h]
    simp
  · have hge : 10 ≤ n := by omega
    rw [dec_ge_ten hge]
    simp

theorem dec_length_pos (n : Nat) : 1 ≤ (dec n).length := by
  cases h : dec n with
  | nil => exact absurd h (dec_ne_nil n)
  | cons _ _ => simp

theorem dec_allDigits (n : Nat) : AllDigits (dec n) := by
  by_cases h : n < 10
  · rw [dec_lt_ten h]
    intro d hd
    simp only [List.mem_singleton] at hd
    omega
  · have hge : 10 ≤ n := by omega
    rw [dec_ge_ten hge]
    have ih := dec_allDigits (n / 10)
    intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd1 | rfl
    · exact ih d hd1
    · omega
termination_by n
decreasing_by omega

theorem dec_noLeadingZero {n : Nat} (hn : 1 ≤ n) : NoLeadingZero (dec n) := by
  by_cases h : n < 10
  · rw [dec_lt_ten h]
    exact ⟨n, [], rfl, hn, h⟩
  · have hge : 10 ≤ n := by omega
    rw [dec_ge_ten hge]
    have hdiv : 1 ≤ n / 10 := by omega
    rcases dec_noLeadingZero hdiv with ⟨d, rest, hdec, hd1, hd10⟩
    rw [hdec]
    exact ⟨d, rest ++ [n % 10], by simp, hd1, hd10⟩
termination_by n
decreasing_by omega

theorem mod_ten_mem_dec (n : Nat) : n % 10 ∈ dec n := by
  by_cases h : n < 10
  · rw [dec_lt_ten h]
    have hm : n % 10 = n := Nat.mod_eq_of_lt h
    simp [hm]
  · have hge : 10 ≤ n := by omega
    rw [dec_ge_ten hge]
    simp

theorem dec_mul_ten_add {m d : Nat} (hm : 1 ≤ m) (hd : d < 10) :
    dec (m * 10 + d) = dec m ++ [d] := by
  have hge : 10 ≤ m * 10 + d := by omega
  rw [dec_ge_ten hge]
  have hdiv : (m * 10 + d) / 10 = m := by omega
  have hmod : (m * 10 + d) % 10 = d := by omega
  rw [hdiv, hmod]

/-! ## `fromDigits` and Round-Trip Lemmas -/

theorem foldl_fromDigits (a : Nat) (w : List Nat) :
    w.foldl (fun acc d => acc * 10 + d) a = a * 10 ^ w.length + fromDigits w := by
  induction w generalizing a with
  | nil =>
      simp [fromDigits]
  | cons d ds ih =>
      simp only [fromDigits, List.foldl_cons, List.length_cons]
      rw [ih (a * 10 + d), ih (0 * 10 + d)]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_succ, Nat.add_mul]
      have hcomm : a * (10 ^ ds.length * 10) = a * 10 * 10 ^ ds.length := by
        rw [Nat.mul_comm (10 ^ ds.length) 10, Nat.mul_assoc]
      omega

theorem fromDigits_append (w₁ w₂ : List Nat) :
    fromDigits (w₁ ++ w₂) = fromDigits w₁ * 10 ^ w₂.length + fromDigits w₂ := by
  unfold fromDigits
  rw [List.foldl_append]
  exact foldl_fromDigits (fromDigits w₁) w₂

@[simp]
theorem fromDigits_nil : fromDigits [] = 0 := rfl

@[simp]
theorem fromDigits_singleton (d : Nat) : fromDigits [d] = d := by
  simp [fromDigits]

@[simp]
theorem fromDigits_cons_zero (w : List Nat) : fromDigits (0 :: w) = fromDigits w := by
  simp [fromDigits]

theorem fromDigits_stripZeros (w : List Nat) : fromDigits (stripZeros w) = fromDigits w := by
  match w with
  | [] => rfl
  | 0 :: rest =>
      simpa [stripZeros, fromDigits_cons_zero] using fromDigits_stripZeros rest
  | (d + 1) :: rest => rfl

theorem fromDigits_dec (n : Nat) : fromDigits (dec n) = n := by
  by_cases h : n < 10
  · rw [dec_lt_ten h, fromDigits_singleton]
  · have hge : 10 ≤ n := by omega
    rw [dec_ge_ten hge, fromDigits_append, fromDigits_dec (n / 10)]
    simp only [List.length_singleton, Nat.pow_one, fromDigits_singleton]
    omega
termination_by n
decreasing_by omega

theorem fromDigits_pos_of_noLeadingZero {w : List Nat} (h : NoLeadingZero w) :
    1 ≤ fromDigits w := by
  rcases h with ⟨d, rest, rfl, hd1, _⟩
  unfold fromDigits
  simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  rw [foldl_fromDigits]
  have hpow : 1 ≤ 10 ^ rest.length := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ d * 10 ^ rest.length := Nat.mul_pos hd1 hpow
  omega

theorem dec_foldl_pos (a : Nat) (w : List Nat) (ha : 1 ≤ a) (hw : AllDigits w) :
    dec (w.foldl (fun acc d => acc * 10 + d) a) = dec a ++ w := by
  induction w generalizing a with
  | nil => simp
  | cons d ds ih =>
      have hd : d < 10 := hw d (by simp)
      have hds : AllDigits ds := fun x hx => hw x (by simp [hx])
      simp only [List.foldl_cons]
      have ha' : 1 ≤ a * 10 + d := by omega
      rw [ih (a * 10 + d) ha' hds, dec_mul_ten_add ha hd]
      simp

theorem dec_fromDigits_of_noLeadingZero {w : List Nat}
    (hw : AllDigits w) (hnz : NoLeadingZero w) :
    dec (fromDigits w) = w := by
  rcases hnz with ⟨d, rest, rfl, hd1, hd10⟩
  have hrest : AllDigits rest := fun x hx => hw x (by simp [hx])
  unfold fromDigits
  simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  rw [dec_foldl_pos d rest hd1 hrest, dec_lt_ten hd10]
  simp

theorem allDigits_stripZeros (w : List Nat) (hw : AllDigits w) :
    AllDigits (stripZeros w) := by
  induction w with
  | nil => exact hw
  | cons d ds ih =>
      cases d with
      | zero => exact ih (fun x hx => hw x (by simp [hx]))
      | succ d => exact hw

theorem noLeadingZero_stripZeros (w : List Nat)
    (hw : AllDigits w) (hne : stripZeros w ≠ []) :
    NoLeadingZero (stripZeros w) := by
  induction w with
  | nil => exact absurd rfl hne
  | cons d ds ih =>
      cases d with
      | zero => exact ih (fun x hx => hw x (by simp [hx])) hne
      | succ d =>
          have hd10 : d + 1 < 10 := hw (d + 1) (by simp)
          exact ⟨d + 1, ds, rfl, by omega, hd10⟩

theorem dec_fromDigits_eq_stripZeros {w : List Nat}
    (hw : AllDigits w) (hne : stripZeros w ≠ []) :
    dec (fromDigits w) = stripZeros w := by
  rw [← fromDigits_stripZeros w]
  exact dec_fromDigits_of_noLeadingZero (allDigits_stripZeros w hw) (noLeadingZero_stripZeros w hw hne)

/-! ## Digit Length & Logarithmic Contraction Bounds -/

theorem dec_length_mono {a b : Nat} (hab : a ≤ b) : (dec a).length ≤ (dec b).length := by
  by_cases hb : b < 10
  · have ha : a < 10 := by omega
    rw [dec_lt_ten ha, dec_lt_ten hb]
    exact Nat.le_refl 1
  · have hbge : 10 ≤ b := by omega
    by_cases ha : a < 10
    · rw [dec_lt_ten ha]
      simp [dec_length_pos]
    · have hage : 10 ≤ a := by omega
      rw [dec_ge_ten hage, dec_ge_ten hbge]
      simp only [List.length_append, List.length_singleton]
      have hdiv : a / 10 ≤ b / 10 := Nat.div_le_div_right hab
      have ih := dec_length_mono hdiv
      omega
termination_by b
decreasing_by omega

theorem dec_length_eq_one_iff {n : Nat} : (dec n).length = 1 ↔ n < 10 := by
  constructor
  · intro h
    by_cases hn : n < 10
    · exact hn
    · have hge : 10 ≤ n := by omega
      rw [dec_ge_ten hge] at h
      simp only [List.length_append, List.length_singleton] at h
      have hp := dec_length_pos (n / 10)
      omega
  · intro hn
    rw [dec_lt_ten hn]
    simp

theorem pow10_le_of_dec_length {n : Nat} (hn : 1 ≤ n) :
    10 ^ ((dec n).length - 1) ≤ n := by
  by_cases h : n < 10
  · rw [dec_lt_ten h]
    simpa using hn
  · have hge : 10 ≤ n := by omega
    have hdiv : 1 ≤ n / 10 := by omega
    have ih := pow10_le_of_dec_length hdiv
    rw [dec_ge_ten hge]
    simp only [List.length_append, List.length_singleton]
    have hpos : 1 ≤ (dec (n / 10)).length := dec_length_pos (n / 10)
    have hsub : (dec (n / 10)).length + 1 - 1 = ((dec (n / 10)).length - 1) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    have hmul : 10 ^ ((dec (n / 10)).length - 1) * 10 ≤ (n / 10) * 10 :=
      Nat.mul_le_mul_right 10 ih
    omega
termination_by n
decreasing_by omega

private theorem four_mul_shift_lt_pow10 (m : Nat) : 4 * (m + 2) < 10 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hpow : 1 ≤ 10 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ]
      omega

theorem four_mul_lt_pow10 {k : Nat} (hk : 2 ≤ k) : 4 * k < 10 ^ (k - 1) := by
  have hk2 : k = (k - 2) + 2 := by omega
  have hsub : k - 1 = (k - 2) + 1 := by omega
  rw [hsub]
  conv => lhs; rw [hk2]
  exact four_mul_shift_lt_pow10 (k - 2)

/-! ## Parity Counters & `diffEO` -/

theorem countEven_append (w₁ w₂ : List Nat) :
    countEven (w₁ ++ w₂) = countEven w₁ + countEven w₂ := by
  simp [countEven, List.filter_append]

theorem countOdd_append (w₁ w₂ : List Nat) :
    countOdd (w₁ ++ w₂) = countOdd w₁ + countOdd w₂ := by
  simp [countOdd, List.filter_append]

theorem countEven_add_countOdd (w : List Nat) :
    countEven w + countOdd w = w.length := by
  induction w with
  | nil => simp [countEven, countOdd]
  | cons d ds ih =>
      simp only [countEven, countOdd, List.filter_cons, List.length_cons]
      by_cases h : d % 2 == 0
      · have hodd : (d % 2 == 1) = false := by
          simp only [beq_iff_eq] at h
          simp only [beq_eq_false_iff_ne]
          omega
        simp [h, hodd]
        have hlen1 : (List.filter (fun d => d % 2 == 0) ds).length = countEven ds := rfl
        have hlen2 : (List.filter (fun d => d % 2 == 1) ds).length = countOdd ds := rfl
        omega
      · have hfalse : (d % 2 == 0) = false := Bool.eq_false_iff.mpr h
        have hodd : (d % 2 == 1) = true := by
          simp only [beq_iff_eq] at h ⊢
          omega
        simp [hfalse, hodd]
        have hlen1 : (List.filter (fun d => d % 2 == 0) ds).length = countEven ds := rfl
        have hlen2 : (List.filter (fun d => d % 2 == 1) ds).length = countOdd ds := rfl
        omega

theorem countEven_le_length (w : List Nat) : countEven w ≤ w.length := by
  have h := countEven_add_countOdd w
  omega

theorem countOdd_le_length (w : List Nat) : countOdd w ≤ w.length := by
  have h := countEven_add_countOdd w
  omega

theorem diffEO_le_length (w : List Nat) : diffEO w ≤ w.length := by
  have he : countEven w ≤ w.length := countEven_le_length w
  have ho : countOdd w ≤ w.length := countOdd_le_length w
  unfold diffEO natDist
  split <;> omega

theorem countEven_pos_of_mem_even {w : List Nat} {d : Nat} (hd : d ∈ w) (he : d % 2 = 0) :
    1 ≤ countEven w := by
  unfold countEven
  exact List.length_filter_pos_iff.mpr ⟨d, hd, by simp [he]⟩

theorem countEven_eq_zero_iff (w : List Nat) :
    countEven w = 0 ↔ ∀ d ∈ w, d % 2 = 1 := by
  unfold countEven
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h d hd
    have hp := h d hd
    simp only [beq_iff_eq] at hp
    omega
  · intro h d hd
    have hp := h d hd
    simp only [beq_iff_eq]
    omega

theorem countEven_dec_pos_of_even {n : Nat} (hn : n % 2 = 0) :
    1 ≤ countEven (dec n) :=
  countEven_pos_of_mem_even (mod_ten_mem_dec n) (by omega)

/-! ## Modulo 3 Sum Lemma & Constructive All-Odd Multiple-of-3 Witness -/

theorem foldl_fromDigits_mod_three (a : Nat) (w : List Nat) :
    w.foldl (fun acc d => acc * 10 + d) a % 3 = (a + w.sum) % 3 := by
  induction w generalizing a with
  | nil => simp
  | cons d ds ih =>
      simp only [List.foldl_cons, List.sum_cons]
      rw [ih (a * 10 + d)]
      omega

theorem fromDigits_mod_three (w : List Nat) :
    fromDigits w % 3 = w.sum % 3 := by
  unfold fromDigits
  simpa using foldl_fromDigits_mod_three 0 w

theorem foldl_ge_rep_ones (w : List Nat) (a b : Nat) (hab : a ≤ b) (hge : ∀ d ∈ w, 1 ≤ d) :
    (List.replicate w.length 1).foldl (fun acc d => acc * 10 + d) a ≤
      w.foldl (fun acc d => acc * 10 + d) b := by
  induction w generalizing a b with
  | nil => simpa using hab
  | cons d ds ih =>
      simp only [List.length_cons, List.replicate_succ, List.foldl_cons]
      have hd1 : 1 ≤ d := hge d (by simp)
      have hds : ∀ x ∈ ds, 1 ≤ x := fun x hx => hge x (by simp [hx])
      exact ih (a * 10 + 1) (b * 10 + d) (by omega) hds

theorem fromDigits_ge_rep_ones {w : List Nat} (hge : ∀ d ∈ w, 1 ≤ d) :
    fromDigits (List.replicate w.length 1) ≤ fromDigits w :=
  foldl_ge_rep_ones w 0 0 (Nat.le_refl 0) hge

private def oddLastDigit (k : Nat) : Nat :=
  if k % 3 = 0 then 3 else if k % 3 = 1 then 5 else 1

private def makeOddMult3List (d : Nat) : List Nat :=
  List.replicate (d - 1) 1 ++ [oddLastDigit (d - 1)]

/-- Constructive witness of a `d`-digit all-odd positive integer divisible by `3`. -/
def makeOddMult3 (d : Nat) : Nat :=
  fromDigits (makeOddMult3List d)

private theorem makeOddMult3List_allDigits (d : Nat) : AllDigits (makeOddMult3List d) := by
  intro x hx
  simp only [makeOddMult3List, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with ⟨_, rfl⟩ | rfl
  · omega
  · unfold oddLastDigit
    split
    · omega
    · split <;> omega

private theorem makeOddMult3List_allOdd (d : Nat) :
    ∀ x ∈ makeOddMult3List d, x % 2 = 1 := by
  intro x hx
  simp only [makeOddMult3List, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
  rcases hx with ⟨_, rfl⟩ | rfl
  · omega
  · unfold oddLastDigit
    split
    · omega
    · split <;> omega

private theorem makeOddMult3List_noLeadingZero (d : Nat) :
    NoLeadingZero (makeOddMult3List d) := by
  cases hd' : d - 1 with
  | zero =>
      simp only [makeOddMult3List, hd', List.replicate_zero, List.nil_append, oddLastDigit]
      exact ⟨3, [], rfl, by omega, by omega⟩
  | succ k =>
      simp only [makeOddMult3List, hd', List.replicate_succ, List.cons_append]
      exact ⟨1, List.replicate k 1 ++ [oddLastDigit (k + 1)], rfl, by omega, by omega⟩

private theorem sum_replicate_one (k : Nat) : (List.replicate k 1).sum = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]; omega

theorem makeOddMult3_spec {d : Nat} (hd : 1 ≤ d) :
    IsAllOdd (makeOddMult3 d) ∧ (dec (makeOddMult3 d)).length = d ∧ makeOddMult3 d % 3 = 0 := by
  have hall : AllDigits (makeOddMult3List d) := makeOddMult3List_allDigits d
  have hnz : NoLeadingZero (makeOddMult3List d) := makeOddMult3List_noLeadingZero d
  have hdec : dec (makeOddMult3 d) = makeOddMult3List d :=
    dec_fromDigits_of_noLeadingZero hall hnz
  have hpos : 1 ≤ makeOddMult3 d := fromDigits_pos_of_noLeadingZero hnz
  have heven : countEven (dec (makeOddMult3 d)) = 0 := by
    rw [hdec, countEven_eq_zero_iff]
    exact makeOddMult3List_allOdd d
  have hlen : (dec (makeOddMult3 d)).length = d := by
    rw [hdec]
    simp only [makeOddMult3List, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hmod : makeOddMult3 d % 3 = 0 := by
    unfold makeOddMult3
    rw [fromDigits_mod_three]
    simp only [makeOddMult3List, List.sum_append, sum_replicate_one, List.sum_singleton, oddLastDigit]
    split
    · omega
    · split <;> omega
  exact ⟨⟨hpos, heven⟩, hlen, hmod⟩

/-! ## Concrete Constants -/

theorem dec_of_fromDigits {w : List Nat} {n : Nat}
    (hw : AllDigits w) (hnz : NoLeadingZero w) (hval : fromDigits w = n) :
    dec n = w := by
  subst hval
  exact dec_fromDigits_of_noLeadingZero hw hnz

theorem dec_4044 : dec 4044 = [4, 0, 4, 4] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨4, [0, 4, 4], rfl, by omega, by omega⟩ rfl

theorem dec_333 : dec 333 = [3, 3, 3] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨3, [3, 3], rfl, by omega, by omega⟩ rfl

theorem dec_999 : dec 999 = [9, 9, 9] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨9, [9, 9], rfl, by omega, by omega⟩ rfl

end Sisyphus4044
