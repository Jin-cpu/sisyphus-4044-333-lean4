/-
  Sisyphus4044.Core
  -----------------
  String transform `Ttilde` and integer transform `T` for the four-field
  Sisyphus map `(E, O, l, |O - E|)`.

  Proves:
  - Theorem 1 (`theorem1_string_attractor`, `theorem1_unique_fixed_point`, `theorem1_unique_limit_cycle`)
  - Key Lemma (`lemma_even_invariant`, `lemma_all_odd_step`)
  - Theorem 3 (`theorem3_even_digit_closure` — Zero False-Positive Even-Digit Closure)
  - Theorem 2 (`theorem2_dual_attractors`, `theorem2_no_cycle_ge_two`)
-/

import Sisyphus4044.Digits

namespace Sisyphus4044

/-- String version `Ttilde`: concatenates `dec E`, `dec O`, `dec l`, `dec |O - E|`, keeping leading zeros. -/
def Ttilde (w : List Nat) : List Nat :=
  dec (countEven w) ++ dec (countOdd w) ++ dec w.length ++ dec (diffEO w)

/-- Integer version `T`: applies `Ttilde` to `dec n` and converts back via `fromDigits` (stripping leading zeros). -/
def T (n : Nat) : Nat :=
  fromDigits (Ttilde (dec n))

/-! ## Basic Structural Lemmas for `Ttilde` -/

theorem Ttilde_allDigits (w : List Nat) : AllDigits (Ttilde w) := by
  intro d hd
  simp only [Ttilde, List.mem_append] at hd
  rcases hd with ((hd | hd) | hd) | hd
  · exact dec_allDigits (countEven w) d hd
  · exact dec_allDigits (countOdd w) d hd
  · exact dec_allDigits w.length d hd
  · exact dec_allDigits (diffEO w) d hd

theorem Ttilde_ne_nil (w : List Nat) : Ttilde w ≠ [] := by
  unfold Ttilde
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  have hpos := dec_length_pos (countEven w)
  omega

theorem Ttilde_length_pos (w : List Nat) : 1 ≤ (Ttilde w).length := by
  cases h : Ttilde w with
  | nil => exact absurd h (Ttilde_ne_nil w)
  | cons _ _ => simp

theorem Ttilde_of_length_le_nine {w : List Nat} (hw : 1 ≤ w.length) (hw9 : w.length ≤ 9) :
    Ttilde w = [countEven w, countOdd w, w.length, diffEO w] := by
  have he : countEven w < 10 := by have := countEven_le_length w; omega
  have ho : countOdd w < 10 := by have := countOdd_le_length w; omega
  have hl : w.length < 10 := by omega
  have hd : diffEO w < 10 := by have := diffEO_le_length w; omega
  unfold Ttilde
  rw [dec_lt_ten he, dec_lt_ten ho, dec_lt_ten hl, dec_lt_ten hd]
  rfl

theorem Ttilde_len_eq_four_of_le_nine {w : List Nat} (hw : 1 ≤ w.length) (hw9 : w.length ≤ 9) :
    (Ttilde w).length = 4 := by
  rw [Ttilde_of_length_le_nine hw hw9]
  rfl

theorem Ttilde_len_lt_of_ge_ten {w : List Nat} (hw : 10 ≤ w.length) :
    (Ttilde w).length < w.length := by
  have hLpos : 1 ≤ w.length := by omega
  have he : (dec (countEven w)).length ≤ (dec w.length).length :=
    dec_length_mono (countEven_le_length w)
  have ho : (dec (countOdd w)).length ≤ (dec w.length).length :=
    dec_length_mono (countOdd_le_length w)
  have hd : (dec (diffEO w)).length ≤ (dec w.length).length :=
    dec_length_mono (diffEO_le_length w)
  have hsum : (Ttilde w).length ≤ 4 * (dec w.length).length := by
    unfold Ttilde
    simp only [List.length_append]
    omega
  have hk2 : 2 ≤ (dec w.length).length := by
    have hpos := dec_length_pos w.length
    by_cases h1 : (dec w.length).length = 1
    · have hlt : w.length < 10 := dec_length_eq_one_iff.mp h1
      omega
    · omega
  have hbound : 4 * (dec w.length).length < 10 ^ ((dec w.length).length - 1) :=
    four_mul_lt_pow10 hk2
  have hpow : 10 ^ ((dec w.length).length - 1) ≤ w.length :=
    pow10_le_of_dec_length hLpos
  omega

/-! ## Theorem 1: Unique Attractor `"4044"` for `Ttilde` -/

theorem Ttilde_fixed_4044 : Ttilde [4, 0, 4, 4] = [4, 0, 4, 4] := by
  rw [Ttilde_of_length_le_nine (by decide) (by decide)]
  decide

private theorem Ttilde_0444 : Ttilde [0, 4, 4, 4] = [4, 0, 4, 4] := by
  rw [Ttilde_of_length_le_nine (by decide) (by decide)]
  decide

private theorem Ttilde_2240 : Ttilde [2, 2, 4, 0] = [4, 0, 4, 4] := by
  rw [Ttilde_of_length_le_nine (by decide) (by decide)]
  decide

private theorem Ttilde_1342 : Ttilde [1, 3, 4, 2] = [2, 2, 4, 0] := by
  rw [Ttilde_of_length_le_nine (by decide) (by decide)]
  decide

private theorem Ttilde_3142 : Ttilde [3, 1, 4, 2] = [2, 2, 4, 0] := by
  rw [Ttilde_of_length_le_nine (by decide) (by decide)]
  decide

theorem Ttilde_len_four_to_4044 {w : List Nat} (hlen : w.length = 4) :
    iter Ttilde 3 w = [4, 0, 4, 4] := by
  have hsum : countEven w + countOdd w = 4 := by
    rw [countEven_add_countOdd, hlen]
  have hstep1 : Ttilde w = [countEven w, countOdd w, 4, diffEO w] := by
    rw [Ttilde_of_length_le_nine (by omega) (by omega), hlen]
  have he4 : countEven w = 0 ∨ countEven w = 1 ∨ countEven w = 2 ∨ countEven w = 3 ∨ countEven w = 4 := by
    omega
  rcases he4 with he | he | he | he | he
  · have ho : countOdd w = 4 := by omega
    have hd : diffEO w = 4 := by unfold diffEO natDist; rw [he, ho]; decide
    rw [he, ho, hd] at hstep1
    simp only [iter_succ, iter_zero, hstep1, Ttilde_0444, Ttilde_fixed_4044]
  · have ho : countOdd w = 3 := by omega
    have hd : diffEO w = 2 := by unfold diffEO natDist; rw [he, ho]; decide
    rw [he, ho, hd] at hstep1
    simp only [iter_succ, iter_zero, hstep1, Ttilde_1342, Ttilde_2240]
  · have ho : countOdd w = 2 := by omega
    have hd : diffEO w = 0 := by unfold diffEO natDist; rw [he, ho]; decide
    rw [he, ho, hd] at hstep1
    simp only [iter_succ, iter_zero, hstep1, Ttilde_2240, Ttilde_fixed_4044]
  · have ho : countOdd w = 1 := by omega
    have hd : diffEO w = 2 := by unfold diffEO natDist; rw [he, ho]; decide
    rw [he, ho, hd] at hstep1
    simp only [iter_succ, iter_zero, hstep1, Ttilde_3142, Ttilde_2240]
  · have ho : countOdd w = 0 := by omega
    have hd : diffEO w = 4 := by unfold diffEO natDist; rw [he, ho]; decide
    rw [he, ho, hd] at hstep1
    simp only [iter_succ, iter_zero, hstep1, Ttilde_fixed_4044]

private theorem Ttilde_hits_le_nine_aux :
    ∀ (m : Nat) (w : List Nat), w.length ≤ m → 1 ≤ w.length →
      ∃ r : Nat, 1 ≤ (iter Ttilde r w).length ∧ (iter Ttilde r w).length ≤ 9
  | 0, w, hm, hw1 => by omega
  | m + 1, w, hm, hw1 => by
      by_cases h9 : w.length ≤ 9
      · exact ⟨0, hw1, h9⟩
      · have h10 : 10 ≤ w.length := by omega
        have hlt : (Ttilde w).length < w.length := Ttilde_len_lt_of_ge_ten h10
        have hpos : 1 ≤ (Ttilde w).length := Ttilde_length_pos w
        rcases Ttilde_hits_le_nine_aux m (Ttilde w) (by omega) hpos with ⟨r, hr1, hr9⟩
        refine ⟨r + 1, ?_, ?_⟩
        · rw [iter_succ_inner]
          exact hr1
        · rw [iter_succ_inner]
          exact hr9

/-- **Theorem 1(a):** Every non-empty decimal string `w` reaches `"4044"` in finitely many steps and remains there forever. -/
theorem theorem1_string_attractor (w : List Nat) (hne : w ≠ []) (_hw : AllDigits w) :
    ∃ k : Nat, 1 ≤ k ∧ ∀ j : Nat, k ≤ j → iter Ttilde j w = [4, 0, 4, 4] := by
  have hw1 : 1 ≤ w.length := by
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  rcases Ttilde_hits_le_nine_aux w.length w (Nat.le_refl _) hw1 with ⟨r, hr1, hr9⟩
  have hlen4 : (iter Ttilde (r + 1) w).length = 4 := by
    rw [iter_succ]
    exact Ttilde_len_eq_four_of_le_nine hr1 hr9
  have hreach : iter Ttilde (r + 4) w = [4, 0, 4, 4] := by
    have hsplit : r + 4 = 3 + (r + 1) := by omega
    rw [hsplit, iter_add]
    exact Ttilde_len_four_to_4044 hlen4
  refine ⟨r + 4, by omega, ?_⟩
  intro j hj
  have hjeq : j = (j - (r + 4)) + (r + 4) := by omega
  rw [hjeq, iter_add, hreach]
  exact iter_fixed Ttilde Ttilde_fixed_4044 (j - (r + 4))

/-- **Theorem 1(b):** `"4044"` is the unique limit cycle (for every period `p ≥ 1`) of `Ttilde`. -/
theorem theorem1_unique_limit_cycle (w : List Nat) (hne : w ≠ []) (hw : AllDigits w)
    (p : Nat) (hp : 1 ≤ p) (hper : iter Ttilde p w = w) :
    w = [4, 0, 4, 4] := by
  have hmult : ∀ m : Nat, iter Ttilde (m * p) w = w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hadd : (m + 1) * p = m * p + p := Nat.succ_mul m p
        rw [hadd, iter_add, hper, ih]
  rcases theorem1_string_attractor w hne hw with ⟨k, _, hk⟩
  have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  rw [← hmult k]
  exact hk (k * p) hle

/-- **Theorem 1(c):** `"4044"` is the unique fixed point of `Ttilde`. -/
theorem theorem1_unique_fixed_point (w : List Nat) (hne : w ≠ []) (hw : AllDigits w)
    (hfix : Ttilde w = w) :
    w = [4, 0, 4, 4] :=
  theorem1_unique_limit_cycle w hne hw 1 (Nat.le_refl 1) (by simpa using hfix)

/-! ## Basic Properties of Integer Map `T` and Key Lemma -/

theorem T_pos (n : Nat) : 1 ≤ T n := by
  unfold T Ttilde
  have hlen : 1 ≤ (dec n).length := dec_length_pos n
  rw [fromDigits_append, fromDigits_append]
  have hpow : 1 ≤ 10 ^ (dec (diffEO (dec n))).length := Nat.one_le_pow _ _ (by omega)
  have hmid : 1 ≤ fromDigits (dec (dec n).length) := by
    rw [fromDigits_dec]
    exact hlen
  have hadd : 1 ≤ fromDigits (dec (countEven (dec n)) ++ dec (countOdd (dec n))) *
      10 ^ (dec (dec n).length).length + fromDigits (dec (dec n).length) :=
    Nat.le_trans hmid (Nat.le_add_left _ _)
  have hmul : 1 ≤ (fromDigits (dec (countEven (dec n)) ++ dec (countOdd (dec n))) *
      10 ^ (dec (dec n).length).length + fromDigits (dec (dec n).length)) *
      10 ^ (dec (diffEO (dec n))).length :=
    Nat.mul_pos hadd hpow
  exact Nat.le_trans hmul (Nat.le_add_right _ _)

theorem iter_T_pos {n : Nat} (hn : 1 ≤ n) : ∀ k : Nat, 1 ≤ iter T k n
  | 0 => hn
  | k + 1 => T_pos (iter T k n)

theorem T_fixed_4044 : T 4044 = 4044 := by
  unfold T
  rw [dec_4044, Ttilde_fixed_4044]
  decide

theorem T_fixed_333 : T 333 = 333 := by
  have hdec333 : dec 333 = [3, 3, 3] := dec_333
  have hce : countEven [3, 3, 3] = 0 := by decide
  have hco : countOdd [3, 3, 3] = 3 := by decide
  have hlen : ([3, 3, 3] : List Nat).length = 3 := rfl
  have hd : diffEO [3, 3, 3] = 3 := by decide
  have hdec0 : dec 0 = [0] := dec_zero
  have hdec3 : dec 3 = [3] := dec_lt_ten (by decide)
  unfold T Ttilde
  rw [hdec333, hce, hco, hlen, hd, hdec0, hdec3]
  decide

/-- **Key Lemma (Part 1 — Even-Digit Invariance & Isomorphism):**
    If `n ≥ 1` has at least one even digit, then `dec (T n) = Ttilde (dec n)` and `T n` still has at least one even digit. -/
theorem lemma_even_invariant {n : Nat} (_hn : 1 ≤ n) (he : 1 ≤ countEven (dec n)) :
    dec (T n) = Ttilde (dec n) ∧ 1 ≤ countEven (dec (T n)) := by
  have hnzE : NoLeadingZero (dec (countEven (dec n))) := dec_noLeadingZero he
  rcases hnzE with ⟨d, rest, hdecE, hd1, hd10⟩
  have hnzT : NoLeadingZero (Ttilde (dec n)) := by
    unfold Ttilde
    rw [hdecE]
    exact ⟨d, rest ++ dec (countOdd (dec n)) ++ dec (dec n).length ++ dec (diffEO (dec n)),
      by simp, hd1, hd10⟩
  have hdecT : dec (T n) = Ttilde (dec n) :=
    dec_fromDigits_of_noLeadingZero (Ttilde_allDigits (dec n)) hnzT
  have heT : 1 ≤ countEven (dec (T n)) := by
    rw [hdecT]
    unfold Ttilde
    rw [countEven_append, countEven_append, countEven_append]
    have hsum : countEven (dec n) + countOdd (dec n) = (dec n).length :=
      countEven_add_countOdd (dec n)
    by_cases hpe : countEven (dec n) % 2 = 0
    · have h1 := countEven_dec_pos_of_even hpe
      omega
    · by_cases hpo : countOdd (dec n) % 2 = 0
      · have h1 := countEven_dec_pos_of_even hpo
        omega
      · have hpl : (dec n).length % 2 = 0 := by omega
        have h1 := countEven_dec_pos_of_even hpl
        omega
  exact ⟨hdecT, heT⟩

/-- **Key Lemma (Part 2 — All-Odd Triple Concatenation):**
    If `n ≥ 1` has `E(n) = 0`, then `dec (T n) = dec l ++ dec l ++ dec l`,
    `E(T n) = 3 * E(l)`, and `l(T n) = 3 * l(l)`, where `l = (dec n).length`. -/
theorem lemma_all_odd_step {n : Nat} (_hn : 1 ≤ n) (he : countEven (dec n) = 0) :
    dec (T n) = dec (dec n).length ++ dec (dec n).length ++ dec (dec n).length ∧
      countEven (dec (T n)) = 3 * countEven (dec (dec n).length) ∧
      (dec (T n)).length = 3 * (dec (dec n).length).length := by
  let L := (dec n).length
  have hLpos : 1 ≤ L := dec_length_pos n
  have hco : countOdd (dec n) = L := by
    have hsum := countEven_add_countOdd (dec n)
    omega
  have hdiff : diffEO (dec n) = L := by
    unfold diffEO natDist
    rw [he, hco]
    have hnot : ¬ (L ≤ 0) := by omega
    simp [hnot]
  have hTtilde : Ttilde (dec n) = 0 :: (dec L ++ dec L ++ dec L) := by
    unfold Ttilde
    change dec (countEven (dec n)) ++ dec (countOdd (dec n)) ++ dec L ++ dec (diffEO (dec n)) = _
    rw [he, hco, hdiff, dec_zero]
    simp [List.append_assoc]
  have hall : AllDigits (dec L ++ dec L ++ dec L) := by
    intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (hd | hd) | hd <;> exact dec_allDigits L d hd
  have hnzL : NoLeadingZero (dec L) := dec_noLeadingZero hLpos
  have hnz3 : NoLeadingZero (dec L ++ dec L ++ dec L) := by
    rcases hnzL with ⟨d, rest, hdecL, hd1, hd10⟩
    rw [hdecL]
    exact ⟨d, rest ++ (d :: rest) ++ (d :: rest), by simp, hd1, hd10⟩
  have hdecT : dec (T n) = dec L ++ dec L ++ dec L := by
    unfold T
    rw [hTtilde, fromDigits_cons_zero]
    exact dec_fromDigits_of_noLeadingZero hall hnz3
  have heT : countEven (dec (T n)) = 3 * countEven (dec L) := by
    rw [hdecT, countEven_append, countEven_append]
    omega
  have hlT : (dec (T n)).length = 3 * (dec L).length := by
    rw [hdecT, List.length_append, List.length_append]
    omega
  exact ⟨hdecT, heT, hlT⟩

/-! ## Theorem 3: Even-Digit Closure (Zero False-Positive Theorem) -/

private theorem even_orbit_sync {n : Nat} (hn : 1 ≤ n) (he : 1 ≤ countEven (dec n)) :
    ∀ j : Nat,
      1 ≤ iter T j n ∧
      1 ≤ countEven (dec (iter T j n)) ∧
      dec (iter T j n) = iter Ttilde j (dec n) := by
  intro j
  induction j with
  | zero => exact ⟨hn, he, rfl⟩
  | succ j ih =>
      rcases ih with ⟨hjpos, hjeven, hjdec⟩
      rcases lemma_even_invariant hjpos hjeven with ⟨hTdec, hTeven⟩
      refine ⟨T_pos (iter T j n), hTeven, ?_⟩
      simp only [iter_succ]
      rw [hTdec, hjdec]

/-- **Theorem 3 (Zero False-Positive Even-Digit Closure):**
    Every positive integer `n` containing at least one even digit (`E(n) ≥ 1`)
    stabilizes at `4044` and can never reach `333`. -/
theorem theorem3_even_digit_closure (n : Nat) (hn : 1 ≤ n) (he : 1 ≤ countEven (dec n)) :
    (∃ k : Nat, 1 ≤ k ∧ ∀ j : Nat, k ≤ j → iter T j n = 4044) ∧
      (∀ j : Nat, iter T j n ≠ 333) := by
  rcases theorem1_string_attractor (dec n) (dec_ne_nil n) (dec_allDigits n) with ⟨k, hk1, hk⟩
  refine ⟨⟨k, hk1, ?_⟩, ?_⟩
  · intro j hj
    have hsync := (even_orbit_sync hn he j).2.2
    rw [← fromDigits_dec (iter T j n), hsync, hk j hj]
    decide
  · intro j h333
    have hjeven := (even_orbit_sync hn he j).2.1
    rw [h333, dec_333] at hjeven
    have hzero : countEven [3, 3, 3] = 0 := by decide
    omega

/-! ## Theorem 2: Dual Attractors (`4044` and `333`) for `T` -/

private theorem all_odd_length_lt {n : Nat} (hn : 1 ≤ n) (he : countEven (dec n) = 0)
    (hlen : 10 ≤ (dec n).length) :
    (dec (T n)).length < (dec n).length := by
  have hstep := (lemma_all_odd_step hn he).2.2
  have hLpos : 1 ≤ (dec n).length := by omega
  have hk2 : 2 ≤ (dec (dec n).length).length := by
    have hpos := dec_length_pos (dec n).length
    by_cases h1 : (dec (dec n).length).length = 1
    · have hlt : (dec n).length < 10 := dec_length_eq_one_iff.mp h1
      omega
    · omega
  have hbound : 4 * (dec (dec n).length).length < 10 ^ ((dec (dec n).length).length - 1) :=
    four_mul_lt_pow10 hk2
  have hpow : 10 ^ ((dec (dec n).length).length - 1) ≤ (dec n).length :=
    pow10_le_of_dec_length hLpos
  omega

private theorem all_odd_hits_le_nine :
    ∀ (m : Nat) (n : Nat),
      1 ≤ n →
      (∀ k : Nat, countEven (dec (iter T k n)) = 0) →
      (dec n).length ≤ m →
      ∃ r : Nat, (dec (iter T r n)).length ≤ 9
  | 0, n, hn, _, hm => by
      have hpos := dec_length_pos n
      omega
  | m + 1, n, hn, hall, hm => by
      by_cases h9 : (dec n).length ≤ 9
      · exact ⟨0, h9⟩
      · have h10 : 10 ≤ (dec n).length := by omega
        have he0 : countEven (dec n) = 0 := hall 0
        have hlt : (dec (T n)).length < (dec n).length := all_odd_length_lt hn he0 h10
        have hall' : ∀ k : Nat, countEven (dec (iter T k (T n))) = 0 := by
          intro k
          rw [← iter_succ_inner T k n]
          exact hall (k + 1)
        rcases all_odd_hits_le_nine m (T n) (T_pos n) hall' (by omega) with ⟨r, hr⟩
        refine ⟨r + 1, ?_⟩
        rw [iter_succ_inner]
        exact hr

/-- **Theorem 2(a):** Every positive integer `n` stabilizes in finitely many steps at either `4044` or `333`. -/
theorem theorem2_dual_attractors (n : Nat) (hn : 1 ≤ n) :
    (∃ k : Nat, ∀ j : Nat, k ≤ j → iter T j n = 4044) ∨
      (∃ k : Nat, ∀ j : Nat, k ≤ j → iter T j n = 333) := by
  by_cases he : ∃ m : Nat, 1 ≤ countEven (dec (iter T m n))
  · left
    rcases he with ⟨m, hm⟩
    have hmpos : 1 ≤ iter T m n := iter_T_pos hn m
    rcases (theorem3_even_digit_closure (iter T m n) hmpos hm).1 with ⟨k, _, hk⟩
    refine ⟨m + k, ?_⟩
    intro j hj
    have hsplit : j = (j - m) + m := by omega
    rw [hsplit, iter_add]
    exact hk (j - m) (by omega)
  · right
    have hall : ∀ k : Nat, countEven (dec (iter T k n)) = 0 := by
      intro k
      by_cases h0 : countEven (dec (iter T k n)) = 0
      · exact h0
      · exact absurd ⟨k, by omega⟩ he
    rcases all_odd_hits_le_nine (dec n).length n hn hall (Nat.le_refl _) with ⟨r, hr9⟩
    let Lr := (dec (iter T r n)).length
    have hLrpos : 1 ≤ Lr := dec_length_pos (iter T r n)
    have hdecLr : dec Lr = [Lr] := dec_lt_ten (by omega)
    have hstep1 : (dec (iter T (r + 1) n)).length = 3 := by
      have hs := (lemma_all_odd_step (iter_T_pos hn r) (hall r)).2.2
      change (dec (T (iter T r n))).length = 3
      rw [hs, show (dec Lr).length = 1 by rw [hdecLr]; rfl]
    have hstep2 : iter T (r + 2) n = 333 := by
      have hs := (lemma_all_odd_step (iter_T_pos hn (r + 1)) (hall (r + 1))).1
      have hdec3 : dec (dec (iter T (r + 1) n)).length = [3] := by
        rw [hstep1]
        exact dec_lt_ten (by decide)
      have hdec2 : dec (iter T (r + 2) n) = [3, 3, 3] := by
        change dec (T (iter T (r + 1) n)) = [3, 3, 3]
        rw [hs, hdec3]
        rfl
      rw [← fromDigits_dec (iter T (r + 2) n), hdec2]
      decide
    refine ⟨r + 2, ?_⟩
    intro j hj
    have hsplit : j = (j - (r + 2)) + (r + 2) := by omega
    rw [hsplit, iter_add, hstep2]
    exact iter_fixed T T_fixed_333 (j - (r + 2))

/-- **Theorem 2(b):** `T` has no periodic cycles of length `≥ 2`, and `{4044, 333}` are its only periodic/fixed points. -/
theorem theorem2_no_cycle_ge_two (n : Nat) (hn : 1 ≤ n) (p : Nat) (hp : 1 ≤ p)
    (hper : iter T p n = n) :
    n = 4044 ∨ n = 333 := by
  have hmult : ∀ m : Nat, iter T (m * p) n = n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hadd : (m + 1) * p = m * p + p := Nat.succ_mul m p
        rw [hadd, iter_add, hper, ih]
  rcases theorem2_dual_attractors n hn with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    rw [← hmult k]
    exact hk (k * p) hle
  · right
    have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    rw [← hmult k]
    exact hk (k * p) hle

end Sisyphus4044
