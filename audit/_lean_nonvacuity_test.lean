/-
  Non-Vacuity & Negative-Witness Check Suite for Sisyphus4044
  -----------------------------------------------------------
  Instantiates concrete ground-truth witnesses (both positive and negative)
  for Theorems 1-4 and Proposition 5 without `native_decide` or `sorry`.
-/

import Sisyphus4044

open Sisyphus4044

private theorem dec_1 : dec 1 = [1] := dec_lt_ten (by decide)
private theorem dec_2 : dec 2 = [2] := dec_lt_ten (by decide)
private theorem dec_3 : dec 3 = [3] := dec_lt_ten (by decide)
private theorem dec_10 : dec 10 = [1, 0] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨1, [0], rfl, by omega, by omega⟩ rfl
private theorem dec_11 : dec 11 = [1, 1] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨1, [1], rfl, by omega, by omega⟩ rfl
private theorem dec_111 : dec 111 = [1, 1, 1] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨1, [1, 1], rfl, by omega, by omega⟩ rfl
private theorem dec_222 : dec 222 = [2, 2, 2] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨2, [2, 2], rfl, by omega, by omega⟩ rfl
private theorem dec_1000 : dec 1000 = [1, 0, 0, 0] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨1, [0, 0, 0], rfl, by omega, by omega⟩ rfl
private theorem dec_1120 : dec 1120 = [1, 1, 2, 0] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨1, [1, 2, 0], rfl, by omega, by omega⟩ rfl
private theorem dec_1342 : dec 1342 = [1, 3, 4, 2] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨1, [3, 4, 2], rfl, by omega, by omega⟩ rfl
private theorem dec_2240 : dec 2240 = [2, 2, 4, 0] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨2, [2, 4, 0], rfl, by omega, by omega⟩ rfl
private theorem dec_3033 : dec 3033 = [3, 0, 3, 3] :=
  dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨3, [0, 3, 3], rfl, by omega, by omega⟩ rfl

private theorem Ttilde_1011 : Ttilde [1, 0, 1, 1] = [1, 3, 4, 2] := by
  rw [Ttilde_of_length_le_nine (by decide) (by decide)]; decide
private theorem Ttilde_1342' : Ttilde [1, 3, 4, 2] = [2, 2, 4, 0] := by
  rw [Ttilde_of_length_le_nine (by decide) (by decide)]; decide
private theorem Ttilde_2240' : Ttilde [2, 2, 4, 0] = [4, 0, 4, 4] := by
  rw [Ttilde_of_length_le_nine (by decide) (by decide)]; decide

-- 1. String transform witnesses
theorem witness_Ttilde_zero :
    Ttilde [0] = [1, 0, 1, 1] ∧ iter Ttilde 4 [0] = [4, 0, 4, 4] := by
  have h1 : Ttilde [0] = [1, 0, 1, 1] := by
    rw [Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  refine ⟨h1, ?_⟩
  simp only [iter_succ, iter_zero, h1, Ttilde_1011, Ttilde_1342', Ttilde_2240']

theorem witness_Ttilde_1357 :
    Ttilde [1, 3, 5, 7] = [0, 4, 4, 4] ∧ iter Ttilde 2 [1, 3, 5, 7] = [4, 0, 4, 4] := by
  have h1 : Ttilde [1, 3, 5, 7] = [0, 4, 4, 4] := by
    rw [Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  have h2 : Ttilde [0, 4, 4, 4] = [4, 0, 4, 4] := by
    rw [Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  exact ⟨h1, by simp only [iter_succ, iter_zero, h1, h2]⟩

theorem witness_Ttilde_fixed : Ttilde [4, 0, 4, 4] = [4, 0, 4, 4] :=
  Ttilde_fixed_4044

-- 2. Integer transform `T` witnesses (Theorem 2 & Theorem 3)
theorem witness_T_10_even :
    iter T 3 10 = 4044 ∧ (∀ j : Nat, iter T j 10 ≠ 333) := by
  have he10 : 1 ≤ countEven (dec 10) := by rw [dec_10]; decide
  have h1 : T 10 = 1120 := by unfold T; rw [dec_10, Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  have h2 : T 1120 = 2240 := by unfold T; rw [dec_1120, Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  have h3 : T 2240 = 4044 := by unfold T; rw [dec_2240, Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  refine ⟨?_, (theorem3_even_digit_closure 10 (by omega) he10).2⟩
  simp only [iter_succ, iter_zero, h1, h2, h3]

theorem witness_T_11_all_odd_to_4044 :
    T 11 = 222 ∧ iter T 5 11 = 4044 := by
  have h1 : T 11 = 222 := by
    unfold T
    rw [dec_11, Ttilde_of_length_le_nine (by decide) (by decide)]
    decide
  have h2 : T 222 = 3033 := by unfold T; rw [dec_222, Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  have h3 : T 3033 = 1342 := by unfold T; rw [dec_3033, Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  have h4 : T 1342 = 2240 := by unfold T; rw [dec_1342, Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  have h5 : T 2240 = 4044 := by unfold T; rw [dec_2240, Ttilde_of_length_le_nine (by decide) (by decide)]; decide
  exact ⟨h1, by simp only [iter_succ, iter_zero, h1, h2, h3, h4, h5]⟩

theorem witness_T_111_r0_len3_hitting_1 :
    IsAllOdd 111 ∧ (dec 111).length = 3 ∧ T 111 = 333 := by
  have hodd : IsAllOdd 111 := ⟨by omega, by rw [dec_111]; decide⟩
  have hlen : (dec 111).length = 3 := by rw [dec_111]; rfl
  exact ⟨hodd, hlen, theorem4_exact_hitting_time_len3 hodd hlen⟩

theorem witness_T_1_r0_len1_hitting_2 :
    IsAllOdd 1 ∧ (dec 1).length = 1 ∧ T 1 ≠ 333 ∧ iter T 2 1 = 333 := by
  have hodd : IsAllOdd 1 := ⟨by omega, by rw [dec_1]; decide⟩
  have hlen : (dec 1).length = 1 := by rw [dec_1]; rfl
  have ht := theorem4_exact_hitting_time_layer0_non3 hodd (Or.inl hlen)
  exact ⟨hodd, hlen, ht.1, ht.2⟩

theorem witness_T_fixed_points : T 333 = 333 ∧ T 4044 = 4044 :=
  ⟨T_fixed_333, T_fixed_4044⟩

-- 3. Basin333 positive & negative witnesses (Theorem 4)
theorem witness_layers_pos :
    Layer 0 3 ∧ Layer 1 111 ∧ Layer 2 L2min ∧ InL_dyn L2min ∧
    L0List.length = 5 ∧ L1List.length = 125 ∧ K2List.length = 41 := by
  have hL0 : Layer 0 3 := ⟨isAllOdd_three, by rw [dec_3]; rfl⟩
  have hL1 : Layer 1 111 := ⟨⟨by omega, by rw [dec_111]; decide⟩, by rw [dec_111]; rfl⟩
  have hL2 : Layer 2 L2min := theorem4_min_layer2.1
  have hdyn : InL_dyn L2min := layer_imp_inL_dyn hL2
  exact ⟨hL0, hL1, hL2, hdyn, theorem4_L0_L1_K2_counts.1, theorem4_L0_L1_K2_counts.2.1,
    theorem4_L0_L1_K2_counts.2.2⟩

theorem witness_layers_neg :
    ¬ InL_dyn 1000 ∧ ¬ InL_dyn 2 ∧ ¬ InL_dyn 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply theorem4_desert_gap 1000 <;> rw [dec_1000] <;> decide
  · intro h
    have h0 := (h 0).2
    rw [iter_zero, dec_2] at h0
    exact absurd h0 (by decide)
  · intro h
    have h0 := (h 0).1
    rw [iter_zero] at h0
    omega

-- 4. Proposition 5 permutation witnesses
theorem witness_prop5 :
    T_len 4404 = 4404 ∧
    (T_diff 4404 = 4404 ∧ T_diff 2134 = 224 ∧ T_diff 224 = 3303 ∧ T_diff 3303 = 2134) ∧
    (T_odd 444 = 333 ∧ T_odd 333 = 3033 ∧ T_odd 3033 = 3142 ∧ T_odd 3142 = 2240 ∧ T_odd 2240 = 444) :=
  ⟨prop5_len_first_unique_4404.1, prop5_diff_first_mixed.1, prop5_odd_first_unique_5cycle.1⟩
