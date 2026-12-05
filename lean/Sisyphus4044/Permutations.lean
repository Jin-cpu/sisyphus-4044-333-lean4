/-
  Sisyphus4044.Permutations
  -------------------------
  Proposition 5 (First-Slot Permutation Phase Transitions):
  Classifies the global dynamics of the three alternative move-to-front
  permutations on positive integers (with leading-zero stripping):
  - `T_len`  = `(l, E, O, D)` -> unique fixed-point attractor `4404`
  - `T_diff` = `(D, E, O, l)` -> fixed point `4404` + 3-cycle `{2134, 224, 3303}`
  - `T_odd`  = `(O, E, l, D)` -> zero fixed points, unique global 5-cycle `{444, 333, 3033, 3142, 2240}`
-/

import Sisyphus4044.Digits

namespace Sisyphus4044

/-- Length-first variant: `(l, E, O, D)`. -/
def T_len (n : Nat) : Nat :=
  fromDigits (dec (dec n).length ++ dec (countEven (dec n)) ++ dec (countOdd (dec n)) ++ dec (diffEO (dec n)))

/-- Difference-first variant: `(D, E, O, l)`. -/
def T_diff (n : Nat) : Nat :=
  fromDigits (dec (diffEO (dec n)) ++ dec (countEven (dec n)) ++ dec (countOdd (dec n)) ++ dec (dec n).length)

/-- Odd-first variant: `(O, E, l, D)`. -/
def T_odd (n : Nat) : Nat :=
  fromDigits (dec (countOdd (dec n)) ++ dec (countEven (dec n)) ++ dec (dec n).length ++ dec (diffEO (dec n)))

/-! ## Generic Positivity & Contraction Bounds -/

private theorem foldl_pos_of_acc_pos (w : List Nat) (acc : Nat) (hacc : 1 ≤ acc) :
    1 ≤ w.foldl (fun s u => s * 10 + u) acc := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons z zs ih =>
      simp only [List.foldl_cons]
      exact ih (acc * 10 + z) (by omega)

private theorem fromDigits_4concat_pos (a b c d : List Nat) (hd : ∃ x ∈ a ++ b ++ c ++ d, 1 ≤ x) :
    1 ≤ fromDigits (a ++ b ++ c ++ d) := by
  rcases hd with ⟨x, hx, hx1⟩
  have hfold : ∀ (w : List Nat) (acc : Nat), x ∈ w → 1 ≤ x → 1 ≤ w.foldl (fun s u => s * 10 + u) acc := by
    intro w acc hmem hx1
    induction w generalizing acc with
    | nil => simp at hmem
    | cons y ys ih =>
        simp only [List.mem_cons] at hmem
        simp only [List.foldl_cons]
        rcases hmem with rfl | hmem
        · exact foldl_pos_of_acc_pos ys (acc * 10 + x) (by omega)
        · exact ih (acc * 10 + y) hmem
  exact hfold _ 0 hx hx1

private theorem len_dec_pos_digit (n : Nat) : ∃ x ∈ dec (dec n).length, 1 ≤ x := by
  rcases dec_noLeadingZero (dec_length_pos n) with ⟨d, rest, hdec, hd1, _⟩
  exact ⟨d, hdec ▸ by simp, hd1⟩

theorem T_len_pos (n : Nat) : 1 ≤ T_len n := by
  unfold T_len
  apply fromDigits_4concat_pos
  rcases len_dec_pos_digit n with ⟨x, hx, hx1⟩
  exact ⟨x, by simp [hx], hx1⟩

theorem T_diff_pos (n : Nat) : 1 ≤ T_diff n := by
  unfold T_diff
  apply fromDigits_4concat_pos
  rcases len_dec_pos_digit n with ⟨x, hx, hx1⟩
  exact ⟨x, by simp [hx], hx1⟩

theorem T_odd_pos (n : Nat) : 1 ≤ T_odd n := by
  unfold T_odd
  apply fromDigits_4concat_pos
  rcases len_dec_pos_digit n with ⟨x, hx, hx1⟩
  exact ⟨x, by simp [hx], hx1⟩

private theorem dec_fromDigits_len_le (w : List Nat) (hw : AllDigits w) (hne : w ≠ []) :
    (dec (fromDigits w)).length ≤ w.length := by
  by_cases hs : stripZeros w = []
  · have hz : fromDigits w = 0 := by rw [← fromDigits_stripZeros, hs]; rfl
    rw [hz, dec_zero]
    cases w with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  · rw [dec_fromDigits_eq_stripZeros hw hs]
    clear hw hs hne
    induction w with
    | nil => simp [stripZeros]
    | cons d ds ih =>
        cases d with
        | zero =>
            change (stripZeros ds).length ≤ ds.length + 1
            omega
        | succ _ => simp [stripZeros]

private theorem allDigits_4concat (a b c d : Nat) :
    AllDigits (dec a ++ dec b ++ dec c ++ dec d) := by
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact dec_allDigits a x hx
  · exact dec_allDigits b x hx
  · exact dec_allDigits c x hx
  · exact dec_allDigits d x hx

private theorem ne_nil_4concat (a b c d : Nat) :
    dec a ++ dec b ++ dec c ++ dec d ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_nil] at hlen
  have := dec_length_pos a
  omega

private theorem len_lt_of_ge_ten_generic (f : Nat → Nat)
    (hf : ∀ n, ∃ a b c d, a ≤ (dec n).length ∧ b ≤ (dec n).length ∧ c ≤ (dec n).length ∧
      d ≤ (dec n).length ∧ f n = fromDigits (dec a ++ dec b ++ dec c ++ dec d))
    {n : Nat} (hn : 10 ≤ (dec n).length) :
    (dec (f n)).length < (dec n).length := by
  rcases hf n with ⟨a, b, c, d, ha, hb, hc, hd, hfeq⟩
  rw [hfeq]
  have hle : (dec (fromDigits (dec a ++ dec b ++ dec c ++ dec d))).length ≤
      (dec a ++ dec b ++ dec c ++ dec d).length :=
    dec_fromDigits_len_le _ (allDigits_4concat a b c d) (ne_nil_4concat a b c d)
  have ha' := dec_length_mono ha
  have hb' := dec_length_mono hb
  have hc' := dec_length_mono hc
  have hd' := dec_length_mono hd
  have hsum : (dec a ++ dec b ++ dec c ++ dec d).length ≤ 4 * (dec (dec n).length).length := by
    simp only [List.length_append]
    omega
  have hk2 : 2 ≤ (dec (dec n).length).length := by
    have hpos := dec_length_pos (dec n).length
    by_cases h1 : (dec (dec n).length).length = 1
    · have hlt := dec_length_eq_one_iff.mp h1
      omega
    · omega
  have hbound := four_mul_lt_pow10 hk2
  have hpow := pow10_le_of_dec_length (dec_length_pos n)
  omega

private theorem hits_le_nine_generic (f : Nat → Nat)
    (hf_pos : ∀ n, 1 ≤ f n)
    (hf_lt : ∀ n, 10 ≤ (dec n).length → (dec (f n)).length < (dec n).length) :
    ∀ (m n : Nat), (dec n).length ≤ m → 1 ≤ n →
      ∃ r : Nat, 1 ≤ (dec (iter f r n)).length ∧ (dec (iter f r n)).length ≤ 9
  | 0, n, hm, _ => by have := dec_length_pos n; omega
  | m + 1, n, hm, hn => by
      by_cases h9 : (dec n).length ≤ 9
      · exact ⟨0, dec_length_pos n, h9⟩
      · have h10 : 10 ≤ (dec n).length := by omega
        have hlt := hf_lt n h10
        rcases hits_le_nine_generic f hf_pos hf_lt m (f n) (by omega) (hf_pos n) with ⟨r, hr1, hr9⟩
        exact ⟨r + 1, by rw [iter_succ_inner]; exact hr1, by rw [iter_succ_inner]; exact hr9⟩

/-! ## Fast Computable Evaluator for `1 ≤ m < 10000` -/

private def eoDigit (d : Nat) : Nat × Nat :=
  if d % 2 == 0 then (1, 0) else (0, 1)

private def eoAdd (x y : Nat × Nat) : Nat × Nat :=
  (x.1 + y.1, x.2 + y.2)

private def eoFast (m : Nat) : Nat × Nat :=
  if m < 10 then eoDigit m
  else if m < 100 then eoAdd (eoDigit (m / 10)) (eoDigit (m % 10))
  else if m < 1000 then
    eoAdd (eoAdd (eoDigit (m / 100)) (eoDigit ((m / 10) % 10))) (eoDigit (m % 10))
  else
    eoAdd (eoAdd (eoDigit (m / 1000)) (eoDigit ((m / 100) % 10)))
          (eoAdd (eoDigit ((m / 10) % 10)) (eoDigit (m % 10)))

private def stepLen4 (m : Nat) : Nat :=
  ((eoFast m).1 + (eoFast m).2) * 1000 + (eoFast m).1 * 100 + (eoFast m).2 * 10 +
    natDist (eoFast m).2 (eoFast m).1

private def stepDiff4 (m : Nat) : Nat :=
  natDist (eoFast m).2 (eoFast m).1 * 1000 + (eoFast m).1 * 100 + (eoFast m).2 * 10 +
    ((eoFast m).1 + (eoFast m).2)

private def stepOdd4 (m : Nat) : Nat :=
  (eoFast m).2 * 1000 + (eoFast m).1 * 100 + ((eoFast m).1 + (eoFast m).2) * 10 +
    natDist (eoFast m).2 (eoFast m).1

private theorem eo_singleton (d : Nat) :
    (countEven [d], countOdd [d]) = eoDigit d := by
  unfold countEven countOdd eoDigit
  by_cases h : d % 2 == 0
  · have hodd : (d % 2 == 1) = false := by
      simp only [beq_iff_eq] at h
      simp only [beq_eq_false_iff_ne]
      omega
    simp [h, hodd]
  · have hfalse : (d % 2 == 0) = false := Bool.eq_false_iff.mpr h
    have hodd : (d % 2 == 1) = true := by
      simp only [beq_iff_eq] at h ⊢
      omega
    simp [hfalse, hodd]

private theorem eo_append (u v : List Nat) :
    (countEven (u ++ v), countOdd (u ++ v)) =
      eoAdd (countEven u, countOdd u) (countEven v, countOdd v) := by
  simp [countEven_append, countOdd_append, eoAdd]

private theorem eoFast_eq {m : Nat} (hm : m < 10000) :
    (countEven (dec m), countOdd (dec m)) = eoFast m := by
  unfold eoFast
  by_cases h10 : m < 10
  · simp [h10, dec_lt_ten h10, eo_singleton]
  · by_cases h100 : m < 100
    · have hge10 : 10 ≤ m := by omega
      have hdiv10 : m / 10 < 10 := by omega
      have hdec : dec m = dec (m / 10) ++ [m % 10] := dec_ge_ten hge10
      rw [hdec, dec_lt_ten hdiv10, eo_append, eo_singleton, eo_singleton]
      simp [h10, h100]
    · by_cases h1000 : m < 1000
      · have hge10 : 10 ≤ m := by omega
        have hge10' : 10 ≤ m / 10 := by omega
        have hdiv100 : (m / 10) / 10 < 10 := by omega
        have hdec : dec m = (dec ((m / 10) / 10) ++ [(m / 10) % 10]) ++ [m % 10] := by
          rw [dec_ge_ten hge10, dec_ge_ten hge10']
        rw [hdec, dec_lt_ten hdiv100, eo_append, eo_append, eo_singleton, eo_singleton, eo_singleton]
        have hdiv_eq : (m / 10) / 10 = m / 100 := by omega
        simp [h10, h100, h1000, hdiv_eq]
      · have hge10 : 10 ≤ m := by omega
        have hge10' : 10 ≤ m / 10 := by omega
        have hge10'' : 10 ≤ (m / 10) / 10 := by omega
        have hdiv1000 : ((m / 10) / 10) / 10 < 10 := by omega
        have hdec : dec m =
            ((dec (((m / 10) / 10) / 10) ++ [((m / 10) / 10) % 10]) ++ [(m / 10) % 10]) ++ [m % 10] := by
          rw [dec_ge_ten hge10, dec_ge_ten hge10', dec_ge_ten hge10'']
        have hsum :
            (countEven (dec m), countOdd (dec m)) =
              eoAdd (eoAdd (eoDigit (m / 1000)) (eoDigit ((m / 100) % 10)))
                    (eoAdd (eoDigit ((m / 10) % 10)) (eoDigit (m % 10))) := by
          rw [hdec, dec_lt_ten hdiv1000, eo_append, eo_append, eo_append,
              eo_singleton, eo_singleton, eo_singleton, eo_singleton]
          have h1 : ((m / 10) / 10) / 10 = m / 1000 := by omega
          have h2 : ((m / 10) / 10) % 10 = (m / 100) % 10 := by omega
          rw [h1, h2]
          simp [eoAdd, Nat.add_assoc]
        rw [hsum]
        simp [h10, h100, h1000]

private theorem fromDigits_4_digits {a b c d : Nat} (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) :
    fromDigits (dec a ++ dec b ++ dec c ++ dec d) = a * 1000 + b * 100 + c * 10 + d := by
  rw [dec_lt_ten ha, dec_lt_ten hb, dec_lt_ten hc, dec_lt_ten hd]
  simp [fromDigits]
  omega

private theorem T_len_of_le_nine {n : Nat} (h9 : (dec n).length ≤ 9) :
    T_len n = (countEven (dec n) + countOdd (dec n)) * 1000 +
      countEven (dec n) * 100 + countOdd (dec n) * 10 + diffEO (dec n) := by
  have he := countEven_le_length (dec n)
  have ho := countOdd_le_length (dec n)
  have hd := diffEO_le_length (dec n)
  have hsum := countEven_add_countOdd (dec n)
  unfold T_len
  rw [fromDigits_4_digits (by omega) (by omega) (by omega) (by omega), hsum]

private theorem T_diff_of_le_nine {n : Nat} (h9 : (dec n).length ≤ 9) :
    T_diff n = diffEO (dec n) * 1000 + countEven (dec n) * 100 +
      countOdd (dec n) * 10 + (countEven (dec n) + countOdd (dec n)) := by
  have he := countEven_le_length (dec n)
  have ho := countOdd_le_length (dec n)
  have hd := diffEO_le_length (dec n)
  have hsum := countEven_add_countOdd (dec n)
  unfold T_diff
  rw [fromDigits_4_digits (by omega) (by omega) (by omega) (by omega), hsum]

private theorem T_odd_of_le_nine {n : Nat} (h9 : (dec n).length ≤ 9) :
    T_odd n = countOdd (dec n) * 1000 + countEven (dec n) * 100 +
      (countEven (dec n) + countOdd (dec n)) * 10 + diffEO (dec n) := by
  have he := countEven_le_length (dec n)
  have ho := countOdd_le_length (dec n)
  have hd := diffEO_le_length (dec n)
  have hsum := countEven_add_countOdd (dec n)
  unfold T_odd
  rw [fromDigits_4_digits (by omega) (by omega) (by omega) (by omega), hsum]

private theorem len_le_nine_of_lt_10000 {m : Nat} (hm : m < 10000) : (dec m).length ≤ 9 := by
  by_cases h10 : m < 10
  · rw [dec_lt_ten h10]; simp
  · by_cases h100 : m < 100
    · rw [dec_ge_ten (by omega), dec_lt_ten (by omega)]; simp
    · by_cases h1000 : m < 1000
      · rw [dec_ge_ten (by omega), dec_ge_ten (by omega : 10 ≤ m / 10),
            dec_lt_ten (by omega : (m / 10) / 10 < 10)]
        simp
      · rw [dec_ge_ten (by omega), dec_ge_ten (by omega : 10 ≤ m / 10),
            dec_ge_ten (by omega : 10 ≤ (m / 10) / 10),
            dec_lt_ten (by omega : ((m / 10) / 10) / 10 < 10)]
        simp

private theorem T_len_eq_stepLen4 {m : Nat} (hm : m < 10000) : T_len m = stepLen4 m := by
  have h9 := len_le_nine_of_lt_10000 hm
  have heo := eoFast_eq hm
  have he : countEven (dec m) = (eoFast m).1 := by rw [← heo]
  have ho : countOdd (dec m) = (eoFast m).2 := by rw [← heo]
  rw [T_len_of_le_nine h9]
  unfold stepLen4 diffEO
  rw [he, ho]

private theorem T_diff_eq_stepDiff4 {m : Nat} (hm : m < 10000) : T_diff m = stepDiff4 m := by
  have h9 := len_le_nine_of_lt_10000 hm
  have heo := eoFast_eq hm
  have he : countEven (dec m) = (eoFast m).1 := by rw [← heo]
  have ho : countOdd (dec m) = (eoFast m).2 := by rw [← heo]
  rw [T_diff_of_le_nine h9]
  unfold stepDiff4 diffEO
  rw [he, ho]

private theorem T_odd_eq_stepOdd4 {m : Nat} (hm : m < 10000) : T_odd m = stepOdd4 m := by
  have h9 := len_le_nine_of_lt_10000 hm
  have heo := eoFast_eq hm
  have he : countEven (dec m) = (eoFast m).1 := by rw [← heo]
  have ho : countOdd (dec m) = (eoFast m).2 := by rw [← heo]
  rw [T_odd_of_le_nine h9]
  unfold stepOdd4 diffEO
  rw [he, ho]

private theorem eoFast_le_4 {m : Nat} (hm : m < 10000) :
    (eoFast m).1 + (eoFast m).2 ≤ 4 := by
  have heo := eoFast_eq hm
  have he : countEven (dec m) = (eoFast m).1 := by rw [← heo]
  have ho : countOdd (dec m) = (eoFast m).2 := by rw [← heo]
  rw [← he, ← ho, countEven_add_countOdd]
  by_cases h10 : m < 10
  · rw [dec_lt_ten h10]; simp
  · by_cases h100 : m < 100
    · rw [dec_ge_ten (by omega), dec_lt_ten (by omega)]; simp
    · by_cases h1000 : m < 1000
      · rw [dec_ge_ten (by omega), dec_ge_ten (by omega : 10 ≤ m / 10),
            dec_lt_ten (by omega : (m / 10) / 10 < 10)]
        simp
      · rw [dec_ge_ten (by omega), dec_ge_ten (by omega : 10 ≤ m / 10),
            dec_ge_ten (by omega : 10 ≤ (m / 10) / 10),
            dec_lt_ten (by omega : ((m / 10) / 10) / 10 < 10)]
        simp

private theorem stepLen4_lt_10000 {m : Nat} (hm : m < 10000) : stepLen4 m < 10000 := by
  have h4 := eoFast_le_4 hm
  unfold stepLen4 natDist
  split <;> omega

private theorem stepDiff4_lt_10000 {m : Nat} (hm : m < 10000) : stepDiff4 m < 10000 := by
  have h4 := eoFast_le_4 hm
  unfold stepDiff4 natDist
  split <;> omega

private theorem stepOdd4_lt_10000 {m : Nat} (hm : m < 10000) : stepOdd4 m < 10000 := by
  have h4 := eoFast_le_4 hm
  unfold stepOdd4 natDist
  split <;> omega

private theorem iter_eq_fast_generic (f fast : Nat → Nat)
    (heq : ∀ m, m < 10000 → f m = fast m)
    (hlt : ∀ m, m < 10000 → fast m < 10000)
    {m : Nat} (hm : m < 10000) :
    ∀ k : Nat, iter f k m = iter fast k m ∧ iter fast k m < 10000
  | 0 => ⟨rfl, hm⟩
  | k + 1 => by
      rcases iter_eq_fast_generic f fast heq hlt hm k with ⟨ih_eq, ih_lt⟩
      simp only [iter_succ]
      rw [ih_eq, heq _ ih_lt]
      exact ⟨rfl, hlt _ ih_lt⟩

private def checkAllEO (p : Nat → Nat → Bool) : Bool :=
  (List.range 10).all fun e =>
    (List.range 10).all fun o =>
      !(1 ≤ e + o && e + o ≤ 9) || p e o

private theorem checkAllEO_elim {p : Nat → Nat → Bool} (h : checkAllEO p = true)
    {e o : Nat} (he : e < 10) (ho : o < 10) (h1 : 1 ≤ e + o) (h9 : e + o ≤ 9) :
    p e o = true := by
  unfold checkAllEO at h
  rw [List.all_eq_true] at h
  have hrow := h e (List.mem_range.mpr he)
  rw [List.all_eq_true] at hrow
  have hcell := hrow o (List.mem_range.mpr ho)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Nat.not_le] at hcell
  rcases hcell with (hbad | hbad) | hgood
  · omega
  · omega
  · exact hgood

private theorem check_len_bool :
    checkAllEO (fun e o =>
      iter stepLen4 6 ((e + o) * 1000 + e * 100 + o * 10 + natDist o e) == 4404) = true := by
  decide

private theorem check_diff_bool :
    checkAllEO (fun e o =>
      (iter stepDiff4 6 (natDist o e * 1000 + e * 100 + o * 10 + (e + o)) == 4404) ||
        (List.range 4).any (fun k =>
          iter stepDiff4 (6 + k) (natDist o e * 1000 + e * 100 + o * 10 + (e + o)) == 2134)) = true := by
  decide

private theorem check_odd_bool :
    checkAllEO (fun e o =>
      (List.range 12).any (fun k =>
        iter stepOdd4 k (o * 1000 + e * 100 + (e + o) * 10 + natDist o e) == 444)) = true := by
  decide

private theorem step_len_from_eo (e o : Nat) (h1 : 1 ≤ e + o) (h9 : e + o ≤ 9) :
    iter T_len 6 ((e + o) * 1000 + e * 100 + o * 10 + natDist o e) = 4404 := by
  have hlt10000 : (e + o) * 1000 + e * 100 + o * 10 + natDist o e < 10000 := by
    unfold natDist; split <;> omega
  have hfast := checkAllEO_elim check_len_bool (by omega) (by omega) h1 h9
  simp only [beq_iff_eq] at hfast
  rw [(iter_eq_fast_generic T_len stepLen4 (fun _ => T_len_eq_stepLen4)
        (fun _ => stepLen4_lt_10000) hlt10000 6).1]
  exact hfast

private theorem step_diff_from_eo (e o : Nat) (h1 : 1 ≤ e + o) (h9 : e + o ≤ 9) :
    iter T_diff 6 (natDist o e * 1000 + e * 100 + o * 10 + (e + o)) = 4404 ∨
    (∃ t : Nat, iter T_diff (6 + t) (natDist o e * 1000 + e * 100 + o * 10 + (e + o)) = 2134) := by
  have hlt10000 : natDist o e * 1000 + e * 100 + o * 10 + (e + o) < 10000 := by
    unfold natDist; split <;> omega
  have hfast := checkAllEO_elim check_diff_bool (by omega) (by omega) h1 h9
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hfast
  rcases hfast with h4404 | ⟨t, _, ht⟩
  · left
    rw [(iter_eq_fast_generic T_diff stepDiff4 (fun _ => T_diff_eq_stepDiff4)
          (fun _ => stepDiff4_lt_10000) hlt10000 6).1]
    exact h4404
  · right
    refine ⟨t, ?_⟩
    rw [(iter_eq_fast_generic T_diff stepDiff4 (fun _ => T_diff_eq_stepDiff4)
          (fun _ => stepDiff4_lt_10000) hlt10000 (6 + t)).1]
    exact ht

private theorem step_odd_from_eo (e o : Nat) (h1 : 1 ≤ e + o) (h9 : e + o ≤ 9) :
    ∃ t : Nat, iter T_odd t (o * 1000 + e * 100 + (e + o) * 10 + natDist o e) = 444 := by
  have hlt10000 : o * 1000 + e * 100 + (e + o) * 10 + natDist o e < 10000 := by
    unfold natDist; split <;> omega
  have hfast := checkAllEO_elim check_odd_bool (by omega) (by omega) h1 h9
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hfast
  rcases hfast with ⟨t, _, ht⟩
  refine ⟨t, ?_⟩
  rw [(iter_eq_fast_generic T_odd stepOdd4 (fun _ => T_odd_eq_stepOdd4)
        (fun _ => stepOdd4_lt_10000) hlt10000 t).1]
  exact ht

/-! ## Proposition 5(a): Length-First Variant `(l, E, O, D)` -> Unique `4404` -/

theorem T_len_fixed_4404 : T_len 4404 = 4404 := by
  rw [T_len_eq_stepLen4 (by omega)]
  decide

private theorem T_len_hits_le_nine (n : Nat) (hn : 1 ≤ n) :
    ∃ r : Nat, 1 ≤ (dec (iter T_len r n)).length ∧ (dec (iter T_len r n)).length ≤ 9 := by
  apply hits_le_nine_generic T_len T_len_pos
  · intro m hm
    apply len_lt_of_ge_ten_generic T_len
    · intro x
      exact ⟨(dec x).length, countEven (dec x), countOdd (dec x), diffEO (dec x),
        Nat.le_refl _, countEven_le_length _, countOdd_le_length _, diffEO_le_length _, rfl⟩
    · exact hm
  · exact Nat.le_refl _
  · exact hn

/-- **Proposition 5(a):** Under `T_len = (l, E, O, D)`, every `n ≥ 1` stabilizes at `4404`,
    which is the unique periodic point for all `p ≥ 1`. -/
theorem prop5_len_first_unique_4404 :
    (T_len 4404 = 4404) ∧
    (∀ n : Nat, 1 ≤ n → ∃ k : Nat, 1 ≤ k ∧ ∀ j : Nat, k ≤ j → iter T_len j n = 4404) ∧
    (∀ n p : Nat, 1 ≤ n → 1 ≤ p → iter T_len p n = n → n = 4404) := by
  have hconv : ∀ n : Nat, 1 ≤ n → ∃ k : Nat, 1 ≤ k ∧ ∀ j : Nat, k ≤ j → iter T_len j n = 4404 := by
    intro n hn
    rcases T_len_hits_le_nine n hn with ⟨r, hr1, hr9⟩
    have hsum := countEven_add_countOdd (dec (iter T_len r n))
    have hTm := T_len_of_le_nine hr9
    have heq6 := step_len_from_eo (countEven (dec (iter T_len r n)))
      (countOdd (dec (iter T_len r n))) (by omega) (by omega)
    have hdiff : diffEO (dec (iter T_len r n)) =
        natDist (countOdd (dec (iter T_len r n))) (countEven (dec (iter T_len r n))) := rfl
    rw [← hdiff, ← hTm] at heq6
    have h7 : iter T_len (r + 7) n = 4404 := by
      rw [show r + 7 = 6 + 1 + r by omega, iter_add, iter_add]
      exact heq6
    refine ⟨r + 7, by omega, ?_⟩
    intro j hj
    rw [show j = (j - (r + 7)) + (r + 7) by omega, iter_add, h7]
    exact iter_fixed T_len T_len_fixed_4404 (j - (r + 7))
  refine ⟨T_len_fixed_4404, hconv, ?_⟩
  intro n p hn hp hper
  have hmult : ∀ m : Nat, iter T_len (m * p) n = n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, iter_add, hper, ih]
  rcases hconv n hn with ⟨k, _, hk⟩
  rw [← hmult k]
  exact hk (k * p) (Nat.le_mul_of_pos_right k hp)

/-! ## Proposition 5(b): Difference-First Variant `(D, E, O, l)` -> `4404` + 3-Cycle `{2134, 224, 3303}` -/

theorem T_diff_cycle_values :
    T_diff 4404 = 4404 ∧ T_diff 2134 = 224 ∧ T_diff 224 = 3303 ∧ T_diff 3303 = 2134 := by
  rw [T_diff_eq_stepDiff4 (by omega), T_diff_eq_stepDiff4 (by omega),
      T_diff_eq_stepDiff4 (by omega), T_diff_eq_stepDiff4 (by omega)]
  decide

private theorem iter_T_diff_2134_mem :
    ∀ k : Nat, iter T_diff k 2134 = 2134 ∨ iter T_diff k 2134 = 224 ∨ iter T_diff k 2134 = 3303
  | 0 => Or.inl rfl
  | k + 1 => by
      rcases iter_T_diff_2134_mem k with hk | hk | hk
      · right; left; simp only [iter_succ, hk, T_diff_cycle_values]
      · right; right; simp only [iter_succ, hk, T_diff_cycle_values]
      · left; simp only [iter_succ, hk, T_diff_cycle_values]

private theorem T_diff_hits_le_nine (n : Nat) (hn : 1 ≤ n) :
    ∃ r : Nat, 1 ≤ (dec (iter T_diff r n)).length ∧ (dec (iter T_diff r n)).length ≤ 9 := by
  apply hits_le_nine_generic T_diff T_diff_pos
  · intro m hm
    apply len_lt_of_ge_ten_generic T_diff
    · intro x
      exact ⟨diffEO (dec x), countEven (dec x), countOdd (dec x), (dec x).length,
        diffEO_le_length _, countEven_le_length _, countOdd_le_length _, Nat.le_refl _, rfl⟩
    · exact hm
  · exact Nat.le_refl _
  · exact hn

/-- **Proposition 5(b):** Under `T_diff = (D, E, O, l)`, every `n ≥ 1` enters either the fixed point `4404`
    or the 3-cycle `{2134, 224, 3303}`, and no other periodic points exist. -/
theorem prop5_diff_first_mixed :
    (T_diff 4404 = 4404 ∧ T_diff 2134 = 224 ∧ T_diff 224 = 3303 ∧ T_diff 3303 = 2134) ∧
    (∀ n : Nat, 1 ≤ n →
      (∃ k : Nat, ∀ j : Nat, k ≤ j → iter T_diff j n = 4404) ∨
      (∃ k : Nat, iter T_diff k n = 2134)) ∧
    (∀ n p : Nat, 1 ≤ n → 1 ≤ p → iter T_diff p n = n →
      n = 4404 ∨ n = 2134 ∨ n = 224 ∨ n = 3303) := by
  have hconv : ∀ n : Nat, 1 ≤ n →
      (∃ k : Nat, ∀ j : Nat, k ≤ j → iter T_diff j n = 4404) ∨
      (∃ k : Nat, iter T_diff k n = 2134) := by
    intro n hn
    rcases T_diff_hits_le_nine n hn with ⟨r, hr1, hr9⟩
    have hsum := countEven_add_countOdd (dec (iter T_diff r n))
    have hTm := T_diff_of_le_nine hr9
    have hcases := step_diff_from_eo (countEven (dec (iter T_diff r n)))
      (countOdd (dec (iter T_diff r n))) (by omega) (by omega)
    have hdiff : diffEO (dec (iter T_diff r n)) =
        natDist (countOdd (dec (iter T_diff r n))) (countEven (dec (iter T_diff r n))) := rfl
    rw [← hdiff, ← hTm] at hcases
    rcases hcases with heq6 | ⟨t, heqt⟩
    · left
      have h7 : iter T_diff (r + 7) n = 4404 := by
        rw [show r + 7 = 6 + 1 + r by omega, iter_add, iter_add]
        exact heq6
      refine ⟨r + 7, ?_⟩
      intro j hj
      rw [show j = (j - (r + 7)) + (r + 7) by omega, iter_add, h7]
      exact iter_fixed T_diff T_diff_cycle_values.1 (j - (r + 7))
    · right
      refine ⟨r + (6 + t + 1), ?_⟩
      rw [show r + (6 + t + 1) = (6 + t) + 1 + r by omega, iter_add, iter_add]
      exact heqt
  refine ⟨T_diff_cycle_values, hconv, ?_⟩
  intro n p hn hp hper
  have hmult : ∀ m : Nat, iter T_diff (m * p) n = n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, iter_add, hper, ih]
  rcases hconv n hn with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    rw [← hmult k]
    exact hk (k * p) (Nat.le_mul_of_pos_right k hp)
  · right
    have hge : k ≤ k * p := Nat.le_mul_of_pos_right k hp
    rw [← hmult k, show k * p = (k * p - k) + k by omega, iter_add, hk]
    exact iter_T_diff_2134_mem (k * p - k)

/-! ## Proposition 5(c): Odd-First Variant `(O, E, l, D)` -> Unique Global 5-Cycle -/

theorem T_odd_cycle_values :
    T_odd 444 = 333 ∧ T_odd 333 = 3033 ∧ T_odd 3033 = 3142 ∧ T_odd 3142 = 2240 ∧ T_odd 2240 = 444 := by
  rw [T_odd_eq_stepOdd4 (by omega), T_odd_eq_stepOdd4 (by omega),
      T_odd_eq_stepOdd4 (by omega), T_odd_eq_stepOdd4 (by omega),
      T_odd_eq_stepOdd4 (by omega)]
  decide

private theorem iter_T_odd_444_mem :
    ∀ k : Nat, iter T_odd k 444 = 444 ∨ iter T_odd k 444 = 333 ∨
      iter T_odd k 444 = 3033 ∨ iter T_odd k 444 = 3142 ∨ iter T_odd k 444 = 2240
  | 0 => Or.inl rfl
  | k + 1 => by
      rcases iter_T_odd_444_mem k with hk | hk | hk | hk | hk
      · right; left; simp only [iter_succ, hk, T_odd_cycle_values]
      · right; right; left; simp only [iter_succ, hk, T_odd_cycle_values]
      · right; right; right; left; simp only [iter_succ, hk, T_odd_cycle_values]
      · right; right; right; right; simp only [iter_succ, hk, T_odd_cycle_values]
      · left; simp only [iter_succ, hk, T_odd_cycle_values]

private theorem T_odd_hits_le_nine (n : Nat) (hn : 1 ≤ n) :
    ∃ r : Nat, 1 ≤ (dec (iter T_odd r n)).length ∧ (dec (iter T_odd r n)).length ≤ 9 := by
  apply hits_le_nine_generic T_odd T_odd_pos
  · intro m hm
    apply len_lt_of_ge_ten_generic T_odd
    · intro x
      exact ⟨countOdd (dec x), countEven (dec x), (dec x).length, diffEO (dec x),
        countOdd_le_length _, countEven_le_length _, Nat.le_refl _, diffEO_le_length _, rfl⟩
    · exact hm
  · exact Nat.le_refl _
  · exact hn

/-- **Proposition 5(c):** Under `T_odd = (O, E, l, D)`, there are zero fixed points,
    every `n ≥ 1` enters the unique 5-cycle `{444, 333, 3033, 3142, 2240}`, and no other periodic points exist. -/
theorem prop5_odd_first_unique_5cycle :
    (T_odd 444 = 333 ∧ T_odd 333 = 3033 ∧ T_odd 3033 = 3142 ∧ T_odd 3142 = 2240 ∧ T_odd 2240 = 444) ∧
    (∀ n : Nat, 1 ≤ n → ∃ k : Nat, iter T_odd k n = 444) ∧
    (∀ n : Nat, 1 ≤ n → T_odd n ≠ n) ∧
    (∀ n p : Nat, 1 ≤ n → 1 ≤ p → iter T_odd p n = n →
      n = 444 ∨ n = 333 ∨ n = 3033 ∨ n = 3142 ∨ n = 2240) := by
  have hconv : ∀ n : Nat, 1 ≤ n → ∃ k : Nat, iter T_odd k n = 444 := by
    intro n hn
    rcases T_odd_hits_le_nine n hn with ⟨r, hr1, hr9⟩
    have hsum := countEven_add_countOdd (dec (iter T_odd r n))
    have hTm := T_odd_of_le_nine hr9
    have hcases := step_odd_from_eo (countEven (dec (iter T_odd r n)))
      (countOdd (dec (iter T_odd r n))) (by omega) (by omega)
    have hdiff : diffEO (dec (iter T_odd r n)) =
        natDist (countOdd (dec (iter T_odd r n))) (countEven (dec (iter T_odd r n))) := rfl
    rw [← hdiff, ← hTm] at hcases
    rcases hcases with ⟨t, heqt⟩
    refine ⟨r + (t + 1), ?_⟩
    rw [show r + (t + 1) = t + 1 + r by omega, iter_add, iter_add]
    exact heqt
  have hnofix : ∀ n : Nat, 1 ≤ n → T_odd n ≠ n := by
    intro n hn hfix
    rcases hconv n hn with ⟨k, hk⟩
    have hEq : n = 444 := by rw [← iter_fixed T_odd hfix k]; exact hk
    rw [hEq, T_odd_cycle_values.1] at hfix
    exact absurd hfix (by decide)
  refine ⟨T_odd_cycle_values, hconv, hnofix, ?_⟩
  intro n p hn hp hper
  have hmult : ∀ m : Nat, iter T_odd (m * p) n = n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, iter_add, hper, ih]
  rcases hconv n hn with ⟨k, hk⟩
  have hge : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  rw [← hmult k, show k * p = (k * p - k) + k by omega, iter_add, hk]
  exact iter_T_odd_444_mem (k * p - k)

end Sisyphus4044
