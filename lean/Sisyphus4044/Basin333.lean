/-
  Sisyphus4044.Basin333
  ---------------------
  Complete characterization of the basin of attraction of `333` under `T`
  (Theorem 4):
  - Dynamical and recursive length-set equivalences (`InL_dyn ↔ InL_rec`)
  - Pairwise disjoint infinite layer tower (`Layer r`) and non-emptiness (`∀ r`)
  - Structural finite enumerations of `Layer 0` (5), `Layer 1` (125), `K_2` (41)
  - Desert gap `4 ≤ l(L) ≤ 36` and exact minimal `Layer 2` length `(10^37 - 1) / 9`
  - Exact hitting times (`1` for `l=3` (`0` at `333`), `2` for `l ∈ {1,5,7,9}`, `r + 2` for `r ≥ 1`)
-/

import Sisyphus4044.Core

namespace Sisyphus4044

/-- Length iteration map `g(m) = 3 * l(m)` governing all-odd orbits of `T`. -/
def g (m : Nat) : Nat :=
  3 * (dec m).length

/-- Dynamical length set: `L` stays inside all-odd positive integers under all iterates `g^j(L)` (`j ≥ 0`). -/
def InL_dyn (L : Nat) : Prop :=
  ∀ j : Nat, IsAllOdd (iter g j L)

/-- Inductive cumulative length hierarchy `Ltilde r`: lengths reaching `3` in `r` steps of `g`. -/
def Ltilde : Nat → Nat → Prop
  | 0, L => L = 3
  | r + 1, L => IsAllOdd L ∧ Ltilde r (g L)

/-- Recursive allowed length set `⋃_{r ≥ 0} Ltilde r`. -/
def InL_rec (L : Nat) : Prop :=
  ∃ r : Nat, Ltilde r L

/-- Pairwise disjoint layer decomposition of `L`. -/
def Layer : Nat → Nat → Prop
  | 0, L => IsAllOdd L ∧ (dec L).length = 1
  | 1, L => IsAllOdd L ∧ (dec L).length = 3
  | r + 2, L => IsAllOdd L ∧ Layer (r + 1) (g L)

/-! ## Basic Helpers for `IsAllOdd` and `g` -/

theorem isAllOdd_three : IsAllOdd 3 := by
  refine ⟨by omega, ?_⟩
  rw [dec_lt_ten (by decide)]
  decide

theorem isAllOdd_333 : IsAllOdd 333 := by
  refine ⟨by omega, ?_⟩
  rw [dec_333]
  decide

theorem isAllOdd_999 : IsAllOdd 999 := by
  refine ⟨by omega, ?_⟩
  rw [dec_999]
  decide

theorem g_pos (m : Nat) : 3 ≤ g m := by
  unfold g
  have h := dec_length_pos m
  omega

theorem g_three : g 3 = 3 := by
  unfold g
  rw [dec_lt_ten (by decide)]
  rfl

theorem iter_g_three (j : Nat) : iter g j 3 = 3 :=
  iter_fixed g g_three j

theorem g_lt_of_ge_ten {m : Nat} (hm : 10 ≤ m) : g m < m := by
  unfold g
  have hmpos : 1 ≤ m := by omega
  have hk2 : 2 ≤ (dec m).length := by
    have hpos := dec_length_pos m
    by_cases h1 : (dec m).length = 1
    · have hlt := dec_length_eq_one_iff.mp h1
      omega
    · omega
  have hbound : 4 * (dec m).length < 10 ^ ((dec m).length - 1) := four_mul_lt_pow10 hk2
  have hpow : 10 ^ ((dec m).length - 1) ≤ m := pow10_le_of_dec_length hmpos
  omega

theorem dec_length_lt_pow10 (n : Nat) : n < 10 ^ (dec n).length := by
  by_cases h : n < 10
  · rw [dec_lt_ten h]
    simpa using h
  · have hge : 10 ≤ n := by omega
    have ih := dec_length_lt_pow10 (n / 10)
    rw [dec_ge_ten hge]
    simp only [List.length_append, List.length_singleton, Nat.pow_succ]
    omega
termination_by n
decreasing_by omega

/-! ## Orbit Synchronization & Dynamical Characterization (Theorem 4a) -/

private theorem orbit_all_odd_len_sync {n : Nat} (hn : 1 ≤ n)
    (hall : ∀ k : Nat, IsAllOdd (iter T k n)) :
    ∀ k : Nat,
      (dec (iter T k n)).length = iter g k (dec n).length ∧
      IsAllOdd (iter g k (dec n).length) := by
  intro k
  induction k with
  | zero =>
      refine ⟨rfl, ?_⟩
      have hlen : 1 ≤ (dec n).length := dec_length_pos n
      have hstep := (lemma_all_odd_step hn (hall 0).2).2.1
      have h1 : countEven (dec (iter T 1 n)) = 0 := (hall 1).2
      change countEven (dec (T n)) = 0 at h1
      rw [hstep] at h1
      change 1 ≤ (dec n).length ∧ countEven (dec (dec n).length) = 0
      exact ⟨hlen, by omega⟩
  | succ k ih =>
      rcases ih with ⟨ihlen, _⟩
      have hkpos : 1 ≤ iter T k n := iter_T_pos hn k
      have hke0 : countEven (dec (iter T k n)) = 0 := (hall k).2
      have hk1pos : 1 ≤ iter T (k + 1) n := iter_T_pos hn (k + 1)
      have hk1e0 : countEven (dec (iter T (k + 1) n)) = 0 := (hall (k + 1)).2
      have hstepL := (lemma_all_odd_step hkpos hke0).2.2
      have hlen_eq : (dec (iter T (k + 1) n)).length = iter g (k + 1) (dec n).length := by
        simp only [iter_succ]
        change (dec (T (iter T k n))).length = g (iter g k (dec n).length)
        rw [hstepL, ihlen]
        rfl
      refine ⟨hlen_eq, ?_⟩
      have hstepE := (lemma_all_odd_step hk1pos hk1e0).2.1
      have hk2e0 : countEven (dec (iter T (k + 2) n)) = 0 := (hall (k + 2)).2
      change countEven (dec (T (iter T (k + 1) n))) = 0 at hk2e0
      rw [hstepE, hlen_eq] at hk2e0
      have hgpos : 1 ≤ iter g (k + 1) (dec n).length := by
        simp only [iter_succ]
        have := g_pos (iter g k (dec n).length)
        omega
      exact ⟨hgpos, by omega⟩

private theorem orbit_sync_of_inL_dyn {n : Nat} (hodd : IsAllOdd n) (hdyn : InL_dyn (dec n).length) :
    ∀ k : Nat,
      IsAllOdd (iter T k n) ∧ (dec (iter T k n)).length = iter g k (dec n).length := by
  intro k
  induction k with
  | zero => exact ⟨hodd, rfl⟩
  | succ k ih =>
      rcases ih with ⟨⟨hkpos, hke0⟩, hklen⟩
      have hstep := lemma_all_odd_step hkpos hke0
      have hdynk : IsAllOdd (iter g k (dec n).length) := hdyn k
      have hlen_eq : (dec (iter T (k + 1) n)).length = iter g (k + 1) (dec n).length := by
        simp only [iter_succ]
        change (dec (T (iter T k n))).length = g (iter g k (dec n).length)
        rw [hstep.2.2, hklen]
        rfl
      have he_eq : countEven (dec (iter T (k + 1) n)) = 0 := by
        change countEven (dec (T (iter T k n))) = 0
        rw [hstep.2.1, hklen, hdynk.2]
      exact ⟨⟨iter_T_pos hodd.1 (k + 1), he_eq⟩, hlen_eq⟩

theorem converges_333_iff_orbit_all_odd {n : Nat} (hn : 1 ≤ n) :
    (∃ k : Nat, iter T k n = 333) ↔ ∀ k : Nat, IsAllOdd (iter T k n) := by
  constructor
  · rintro ⟨k, hk⟩ j
    refine ⟨iter_T_pos hn j, ?_⟩
    by_cases hj0 : countEven (dec (iter T j n)) = 0
    · exact hj0
    · exfalso
      have hjpos : 1 ≤ countEven (dec (iter T j n)) := by omega
      by_cases hjk : j ≤ k
      · have heq : iter T (k - j) (iter T j n) = 333 := by
          rw [← iter_add, show k - j + j = k by omega]
          exact hk
        exact (theorem3_even_digit_closure (iter T j n) (iter_T_pos hn j) hjpos).2 (k - j) heq
      · have heq : iter T j n = 333 := by
          rw [show j = (j - k) + k by omega, iter_add, hk]
          exact iter_fixed T T_fixed_333 (j - k)
        rw [heq, dec_333] at hjpos
        have hzero : countEven [3, 3, 3] = 0 := by decide
        omega
  · intro hall
    rcases theorem2_dual_attractors n hn with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      have h4044 : iter T k n = 4044 := hk k (Nat.le_refl k)
      have he0 : countEven (dec 4044) = 0 := h4044 ▸ (hall k).2
      rw [dec_4044] at he0
      exact absurd he0 (by decide)
    · exact ⟨k, hk k (Nat.le_refl k)⟩

/-- **Theorem 4(a) (Dynamical Characterization):**
    `n ≥ 1` converges to `333` under `T` iff `n ∈ A` and `g^j(l(n)) ∈ A` for all `j ≥ 0`. -/
theorem theorem4_basin333_dynamical (n : Nat) (hn : 1 ≤ n) :
    (∃ k : Nat, iter T k n = 333) ↔ IsAllOdd n ∧ InL_dyn (dec n).length := by
  rw [converges_333_iff_orbit_all_odd hn]
  constructor
  · intro hall
    refine ⟨hall 0, ?_⟩
    intro j
    exact (orbit_all_odd_len_sync hn hall j).2
  · rintro ⟨hodd, hdyn⟩ k
    exact (orbit_sync_of_inL_dyn hodd hdyn k).1

/-! ## Equivalence of Dynamical and Recursive Sets (Theorem 4b) -/

private theorem inL_dyn_of_ltilde {r L : Nat} (h : Ltilde r L) : InL_dyn L := by
  induction r generalizing L with
  | zero =>
      change L = 3 at h
      subst h
      intro j
      rw [iter_g_three]
      exact isAllOdd_three
  | succ r ih =>
      rcases h with ⟨hodd, hnext⟩
      have ih' := ih hnext
      intro j
      cases j with
      | zero => exact hodd
      | succ j =>
          rw [iter_succ_inner]
          exact ih' j

private theorem g_hits_le_nine :
    ∀ (m L : Nat), L ≤ m → ∃ r : Nat, iter g r L ≤ 9
  | 0, L, hL => ⟨0, by rw [iter_zero]; omega⟩
  | m + 1, L, hL => by
      by_cases h9 : L ≤ 9
      · exact ⟨0, by rw [iter_zero]; exact h9⟩
      · have h10 : 10 ≤ L := by omega
        have hlt : g L < L := g_lt_of_ge_ten h10
        rcases g_hits_le_nine m (g L) (by omega) with ⟨r, hr⟩
        refine ⟨r + 1, ?_⟩
        rw [iter_succ_inner]
        exact hr

private theorem ltilde_of_inL_dyn_aux :
    ∀ (r L : Nat), InL_dyn L → iter g r L = 3 → Ltilde r L
  | 0, L, _, h3 => h3
  | r + 1, L, hdyn, h3 => by
      refine ⟨hdyn 0, ltilde_of_inL_dyn_aux r (g L) ?_ ?_⟩
      · intro j
        rw [← iter_succ_inner]
        exact hdyn (j + 1)
      · rw [← iter_succ_inner]
        exact h3

/-- **Theorem 4(b):** The dynamical length set `InL_dyn` equals the recursive tower `InL_rec`. -/
theorem theorem4_length_set_equiv (L : Nat) : InL_dyn L ↔ InL_rec L := by
  constructor
  · intro hdyn
    rcases g_hits_le_nine L L (Nat.le_refl L) with ⟨r, hr9⟩
    have hrpos : 1 ≤ iter g r L := (hdyn r).1
    have hr3 : iter g (r + 1) L = 3 := by
      simp only [iter_succ]
      change g (iter g r L) = 3
      have hlt10 : iter g r L < 10 := by omega
      rw [show g (iter g r L) = 3 * (dec (iter g r L)).length from rfl, dec_lt_ten hlt10]
      rfl
    exact ⟨r + 1, ltilde_of_inL_dyn_aux (r + 1) L hdyn hr3⟩
  · rintro ⟨r, hr⟩
    exact inL_dyn_of_ltilde hr

/-- **Theorem 4(c) (Recursive Characterization):**
    `n ≥ 1` converges to `333` iff `n ∈ A` and `l(n) ∈ L_rec`. -/
theorem theorem4_basin333_recursive (n : Nat) (hn : 1 ≤ n) :
    (∃ k : Nat, iter T k n = 333) ↔ IsAllOdd n ∧ InL_rec (dec n).length := by
  rw [theorem4_basin333_dynamical n hn, theorem4_length_set_equiv]

/-! ## Pairwise Disjoint Layer Decomposition (Theorem 4d) -/

private theorem layer_ge_two_g_ge_100 {r L : Nat} (h : Layer (r + 1) L) :
    100 ≤ L := by
  cases r with
  | zero =>
      have hlen3 : (dec L).length = 3 := h.2
      have hpow : 10 ^ ((dec L).length - 1) ≤ L := pow10_le_of_dec_length h.1.1
      rw [hlen3] at hpow
      omega
  | succ r =>
      have hg : Layer (r + 1) (g L) := h.2
      have hg100 : 100 ≤ g L := layer_ge_two_g_ge_100 hg
      unfold g at hg100
      have hlen : 34 ≤ (dec L).length := by omega
      have hpow : 10 ^ ((dec L).length - 1) ≤ L := pow10_le_of_dec_length h.1.1
      have hpow33 : 10 ^ 2 ≤ 10 ^ ((dec L).length - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h100 : 100 = 10 ^ 2 := by decide
      exact Nat.le_trans (h100 ▸ hpow33) hpow

theorem layer_len_ge_34_of_ge_two {r L : Nat} (h : Layer (r + 2) L) :
    34 ≤ (dec L).length := by
  have hg : 100 ≤ g L := layer_ge_two_g_ge_100 h.2
  unfold g at hg
  omega

private theorem layer_imp_ltilde {r L : Nat} (h : Layer r L) : Ltilde (r + 1) L := by
  match r with
  | 0 =>
      rcases h with ⟨hodd, hlen1⟩
      have hL9 : L < 10 := dec_length_eq_one_iff.mp hlen1
      have hg3 : g L = 3 := by
        unfold g
        rw [hlen1]
      exact ⟨hodd, hg3⟩
  | 1 =>
      rcases h with ⟨hodd, hlen3⟩
      have hg9 : g L = 9 := by
        unfold g
        rw [hlen3]
      have hodd9 : IsAllOdd 9 := ⟨by omega, by rw [dec_lt_ten (by decide)]; decide⟩
      have hg93 : g 9 = 3 := by
        unfold g
        rw [dec_lt_ten (by decide)]
        rfl
      exact ⟨hodd, hg9 ▸ ⟨hodd9, hg93⟩⟩
  | r + 2 =>
      rcases h with ⟨hodd, hnext⟩
      exact ⟨hodd, layer_imp_ltilde hnext⟩

private theorem ltilde_imp_exists_layer {r L : Nat} (h : Ltilde r L) :
    ∃ s : Nat, Layer s L := by
  induction r generalizing L with
  | zero =>
      change L = 3 at h
      subst h
      exact ⟨0, isAllOdd_three, by rw [dec_lt_ten (by decide)]; rfl⟩
  | succ r ih =>
      rcases h with ⟨hodd, hnext⟩
      rcases ih hnext with ⟨s, hs⟩
      cases s with
      | zero =>
          rcases hs with ⟨hgodd, hglen1⟩
          have hg9 : g L < 10 := dec_length_eq_one_iff.mp hglen1
          unfold g at hg9
          have hpos : 1 ≤ (dec L).length := dec_length_pos L
          have hle3 : (dec L).length = 1 ∨ (dec L).length = 2 ∨ (dec L).length = 3 := by omega
          rcases hle3 with hl | hl | hl
          · exact ⟨0, hodd, hl⟩
          · exfalso
            have hg6 : g L = 6 := by unfold g; rw [hl]
            rw [hg6] at hgodd
            have he6 : countEven (dec 6) = 0 := hgodd.2
            rw [dec_lt_ten (by decide)] at he6
            exact absurd he6 (by decide)
          · exact ⟨1, hodd, hl⟩
      | succ s =>
          exact ⟨s + 2, hodd, hs⟩

private theorem layer_disjoint_aux :
    ∀ (r₁ r₂ L : Nat), Layer r₁ L → Layer r₂ L → r₁ = r₂
  | 0, 0, _, _, _ => rfl
  | 0, 1, L, h1, h2 => by
      have a1 := h1.2
      have a2 := h2.2
      omega
  | 0, r₂ + 2, L, h1, h2 => by
      have a1 := h1.2
      have a2 := layer_len_ge_34_of_ge_two h2
      omega
  | 1, 0, L, h1, h2 => by
      have a1 := h1.2
      have a2 := h2.2
      omega
  | 1, 1, _, _, _ => rfl
  | 1, r₂ + 2, L, h1, h2 => by
      have a1 := h1.2
      have a2 := layer_len_ge_34_of_ge_two h2
      omega
  | r₁ + 2, 0, L, h1, h2 => by
      have a1 := layer_len_ge_34_of_ge_two h1
      have a2 := h2.2
      omega
  | r₁ + 2, 1, L, h1, h2 => by
      have a1 := layer_len_ge_34_of_ge_two h1
      have a2 := h2.2
      omega
  | r₁ + 2, r₂ + 2, L, h1, h2 => by
      have hrec := layer_disjoint_aux (r₁ + 1) (r₂ + 1) (g L) h1.2 h2.2
      omega

/-- **Theorem 4(d):** `InL_rec` (and hence `InL_dyn`) decomposes into the pairwise disjoint layer tower `Layer r`. -/
theorem theorem4_layer_decomposition :
    (∀ L : Nat, InL_rec L ↔ ∃ r : Nat, Layer r L) ∧
    (∀ r₁ r₂ L : Nat, Layer r₁ L → Layer r₂ L → r₁ = r₂) := by
  constructor
  · intro L
    constructor
    · rintro ⟨r, hr⟩
      exact ltilde_imp_exists_layer hr
    · rintro ⟨r, hr⟩
      exact ⟨r + 1, layer_imp_ltilde hr⟩
  · exact layer_disjoint_aux

theorem layer_imp_inL_dyn {r L : Nat} (h : Layer r L) : InL_dyn L :=
  (theorem4_length_set_equiv L).mpr ⟨r + 1, layer_imp_ltilde h⟩

/-! ## Infinite Non-Empty Tower (Theorem 4e) -/

/-- **Theorem 4(e):** Every layer `Layer r` (`r ≥ 0`) is non-empty and contains a multiple of `3`. -/
theorem theorem4_layer_nonempty (r : Nat) : ∃ L : Nat, Layer r L ∧ L % 3 = 0 := by
  match r with
  | 0 =>
      refine ⟨3, ⟨isAllOdd_three, by rw [dec_lt_ten (by decide)]; rfl⟩, by decide⟩
  | 1 =>
      have hspec := makeOddMult3_spec (d := 3) (by omega)
      exact ⟨makeOddMult3 3, ⟨hspec.1, hspec.2.1⟩, hspec.2.2⟩
  | r + 2 =>
      rcases theorem4_layer_nonempty (r + 1) with ⟨M, hM, hMmod⟩
      have hMpos : 1 ≤ M := by
        cases r with
        | zero => exact hM.1.1
        | succ _ => exact hM.1.1
      have hdpos : 1 ≤ M / 3 := by omega
      have hspec := makeOddMult3_spec hdpos
      refine ⟨makeOddMult3 (M / 3), ⟨hspec.1, ?_⟩, hspec.2.2⟩
      have hgM : g (makeOddMult3 (M / 3)) = M := by
        unfold g
        rw [hspec.2.1]
        omega
      rw [hgM]
      exact hM

private theorem layer_iter_g_three :
    ∀ (r L : Nat), Layer r L → iter g (r + 1) L = 3
  | 0, L, h => by
      simp only [iter_succ, iter_zero]
      unfold g
      rw [h.2]
  | 1, L, h => by
      have hg9 : g L = 9 := by unfold g; rw [h.2]
      change g (g L) = 3
      rw [hg9]
      unfold g
      rw [dec_lt_ten (by decide)]
      rfl
  | r + 2, L, h => by
      rw [show r + 2 + 1 = (r + 1 + 1) + 1 by omega, iter_succ_inner]
      exact layer_iter_g_three (r + 1) (g L) h.2

private theorem layer_pos {r L : Nat} (h : Layer r L) : 1 ≤ L := by
  cases r with
  | zero => exact h.1.1
  | succ r =>
      cases r with
      | zero => exact h.1.1
      | succ _ => exact h.1.1

/-- **Theorem 4(f) (Infinite Tower Witness in Basin of `333`):**
    For every `r ≥ 0`, there exists `n ≥ 1` with `l(n) ∈ Layer r` and `iter T (r + 2) n = 333`. -/
theorem theorem4_basin333_infinite_tower (r : Nat) :
    ∃ n : Nat, 1 ≤ n ∧ IsAllOdd n ∧ Layer r (dec n).length ∧ iter T (r + 2) n = 333 := by
  rcases theorem4_layer_nonempty r with ⟨L, hL, _⟩
  have hLpos : 1 ≤ L := layer_pos hL
  have hspec := makeOddMult3_spec hLpos
  let n := makeOddMult3 L
  have hnodd : IsAllOdd n := hspec.1
  have hnlen : (dec n).length = L := hspec.2.1
  have hLdyn : InL_dyn (dec n).length := by
    rw [hnlen]
    exact layer_imp_inL_dyn hL
  have hsync := orbit_sync_of_inL_dyn hnodd hLdyn
  have hL_reach3 : iter g (r + 1) L = 3 := layer_iter_g_three r L hL
  have hlen_r1 : (dec (iter T (r + 1) n)).length = 3 := by
    rw [(hsync (r + 1)).2, hnlen, hL_reach3]
  have h333 : iter T (r + 2) n = 333 := by
    have hr1odd := (hsync (r + 1)).1
    have hstep := (lemma_all_odd_step hr1odd.1 hr1odd.2).1
    have hdec3 : dec (dec (iter T (r + 1) n)).length = [3] := by
      rw [hlen_r1]
      exact dec_lt_ten (by decide)
    have hdec333 : dec (iter T (r + 2) n) = [3, 3, 3] := by
      change dec (T (iter T (r + 1) n)) = [3, 3, 3]
      rw [hstep, hdec3]
      rfl
    rw [← fromDigits_dec (iter T (r + 2) n), hdec333]
    decide
  refine ⟨n, hnodd.1, hnodd, ?_, h333⟩
  rw [hnlen]
  exact hL

/-! ## Exact Finite Enumerations of `Layer 0` (5), `Layer 1` (125), `K_2` (41) -/

def oddDigitsList : List Nat := [1, 3, 5, 7, 9]

def L0List : List Nat := oddDigitsList

def L1List : List Nat :=
  oddDigitsList.flatMap fun a =>
    oddDigitsList.flatMap fun b =>
      oddDigitsList.map fun c => a * 100 + b * 10 + c

def K2List : List Nat :=
  (L1List.filter (fun m => m % 3 == 0)).map (· / 3)

private theorem mem_oddDigitsList {d : Nat} : d ∈ oddDigitsList ↔ d < 10 ∧ d % 2 = 1 := by
  unfold oddDigitsList
  constructor
  · intro hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  · rintro ⟨hd10, hdodd⟩
    have hcases : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hcases

private theorem oddDigitsList_nodup : oddDigitsList.Nodup := by decide

private theorem nodup_map_inj_on {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, f a₁ = f a₂ → a₁ = a₂) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl ⊢
      refine ⟨?_, ih hl.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
      rintro ⟨x, hx, heq⟩
      have haeq := hinj x (by simp [hx]) a (by simp) heq
      subst haeq
      exact hl.1 hx

private theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → ¬ b ∈ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.nodup_append, List.nodup_cons] at hl ⊢
      refine ⟨hf a (by simp), ih hl.2 (fun x hx => hf x (by simp [hx]))
        (fun x hx y hy hne => hdisj x (by simp [hx]) y (by simp [hy]) hne), ?_⟩
      intro b hb1 b' hb2 heq
      subst heq
      rw [List.mem_flatMap] at hb2
      rcases hb2 with ⟨a₂, ha₂, hb₂⟩
      have hne : a ≠ a₂ := fun h => hl.1 (h ▸ ha₂)
      exact hdisj a (by simp) a₂ (by simp [ha₂]) hne b hb1 hb₂

private theorem nodup_filter_of {α : Type} {l : List α} (p : α → Bool) (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.nodup_cons, List.filter_cons] at hl ⊢
      by_cases hp : p a = true
      · simp only [hp, ↓reduceIte, List.nodup_cons, List.mem_filter]
        exact ⟨fun h => hl.1 h.1, ih hl.2⟩
      · have hfalse : p a = false := Bool.eq_false_iff.mpr hp
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ih hl.2

theorem L0List_spec :
    L0List.length = 5 ∧ L0List.Nodup ∧ (∀ L : Nat, L ∈ L0List ↔ Layer 0 L) := by
  refine ⟨rfl, oddDigitsList_nodup, ?_⟩
  intro L
  rw [show L ∈ L0List ↔ L < 10 ∧ L % 2 = 1 from mem_oddDigitsList]
  constructor
  · rintro ⟨h10, hodd⟩
    refine ⟨⟨by omega, ?_⟩, dec_length_eq_one_iff.mpr h10⟩
    rw [dec_lt_ten h10]
    exact (countEven_eq_zero_iff [L]).mpr (fun d hd => by simp at hd; omega)
  · rintro ⟨⟨_, he0⟩, hlen1⟩
    have h10 : L < 10 := dec_length_eq_one_iff.mp hlen1
    rw [dec_lt_ten h10, countEven_eq_zero_iff] at he0
    exact ⟨h10, he0 L (by simp)⟩

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.succ_mul]
      omega

theorem L1List_spec :
    L1List.length = 125 ∧ L1List.Nodup ∧ (∀ L : Nat, L ∈ L1List ↔ Layer 1 L) := by
  have hlen : L1List.length = 125 := by
    unfold L1List
    rw [length_flatMap_const oddDigitsList _ 25]
    · rfl
    · intro a _
      rw [length_flatMap_const oddDigitsList _ 5]
      · rfl
      · intro b _
        simp [oddDigitsList]
  have hnodup : L1List.Nodup := by
    unfold L1List
    apply nodup_flatMap_of oddDigitsList_nodup
    · intro a ha
      have ha10 : a < 10 := (mem_oddDigitsList.mp ha).1
      apply nodup_flatMap_of oddDigitsList_nodup
      · intro b hb
        have hb10 : b < 10 := (mem_oddDigitsList.mp hb).1
        apply nodup_map_inj_on oddDigitsList_nodup
        intro c₁ hc₁ c₂ hc₂ heq
        have hc₁10 : c₁ < 10 := (mem_oddDigitsList.mp hc₁).1
        have hc₂10 : c₂ < 10 := (mem_oddDigitsList.mp hc₂).1
        omega
      · intro b₁ hb₁ b₂ hb₂ hne x hx₁ hx₂
        rw [List.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨c₁, hc₁, rfl⟩
        rcases hx₂ with ⟨c₂, hc₂, heq⟩
        have hb₁10 := (mem_oddDigitsList.mp hb₁).1
        have hb₂10 := (mem_oddDigitsList.mp hb₂).1
        have hc₁10 := (mem_oddDigitsList.mp hc₁).1
        have hc₂10 := (mem_oddDigitsList.mp hc₂).1
        omega
    · intro a₁ ha₁ a₂ ha₂ hne x hx₁ hx₂
      rw [List.mem_flatMap] at hx₁ hx₂
      rcases hx₁ with ⟨b₁, hb₁, hx₁⟩
      rcases hx₂ with ⟨b₂, hb₂, hx₂⟩
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨c₁, hc₁, rfl⟩
      rcases hx₂ with ⟨c₂, hc₂, heq⟩
      have ha₁10 := (mem_oddDigitsList.mp ha₁).1
      have ha₂10 := (mem_oddDigitsList.mp ha₂).1
      have hb₁10 := (mem_oddDigitsList.mp hb₁).1
      have hb₂10 := (mem_oddDigitsList.mp hb₂).1
      have hc₁10 := (mem_oddDigitsList.mp hc₁).1
      have hc₂10 := (mem_oddDigitsList.mp hc₂).1
      omega
  refine ⟨hlen, hnodup, ?_⟩
  intro L
  constructor
  · intro hmem
    unfold L1List at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨a, ha, hmem⟩
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨b, hb, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨c, hc, rfl⟩
    have ha' := mem_oddDigitsList.mp ha
    have hb' := mem_oddDigitsList.mp hb
    have hc' := mem_oddDigitsList.mp hc
    have hall : AllDigits [a, b, c] := by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    have hnz : NoLeadingZero [a, b, c] := ⟨a, [b, c], rfl, by omega, ha'.1⟩
    have hval : fromDigits [a, b, c] = a * 100 + b * 10 + c := by
      simp [fromDigits]
      omega
    have hdec : dec (a * 100 + b * 10 + c) = [a, b, c] := dec_of_fromDigits hall hnz hval
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [hdec, countEven_eq_zero_iff]
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    · rw [hdec]; rfl
  · rintro ⟨⟨hpos, he0⟩, hlen3⟩
    have hall := dec_allDigits L
    rw [countEven_eq_zero_iff] at he0
    cases hd : dec L with
    | nil => simp [hd] at hlen3
    | cons a r1 =>
        cases r1 with
        | nil => simp [hd] at hlen3
        | cons b r2 =>
            cases r2 with
            | nil => simp [hd] at hlen3
            | cons c r3 =>
                cases r3 with
                | cons _ _ => simp [hd] at hlen3
                | nil =>
                    have ha : a ∈ oddDigitsList := mem_oddDigitsList.mpr
                      ⟨hall a (hd ▸ by simp), he0 a (hd ▸ by simp)⟩
                    have hb : b ∈ oddDigitsList := mem_oddDigitsList.mpr
                      ⟨hall b (hd ▸ by simp), he0 b (hd ▸ by simp)⟩
                    have hc : c ∈ oddDigitsList := mem_oddDigitsList.mpr
                      ⟨hall c (hd ▸ by simp), he0 c (hd ▸ by simp)⟩
                    have hLval : L = a * 100 + b * 10 + c := by
                      rw [← fromDigits_dec L, hd]
                      simp [fromDigits]
                      omega
                    rw [hLval]
                    unfold L1List
                    rw [List.mem_flatMap]
                    refine ⟨a, ha, ?_⟩
                    rw [List.mem_flatMap]
                    refine ⟨b, hb, ?_⟩
                    rw [List.mem_map]
                    exact ⟨c, hc, rfl⟩

theorem K2List_spec :
    K2List.length = 41 ∧ K2List.Nodup ∧ (∀ d : Nat, d ∈ K2List ↔ Layer 1 (3 * d)) := by
  have hlen : K2List.length = 41 := by decide
  have hnodup : K2List.Nodup := by
    unfold K2List
    apply nodup_map_inj_on (nodup_filter_of _ L1List_spec.2.1)
    intro m₁ hm₁ m₂ hm₂ heq
    rw [List.mem_filter] at hm₁ hm₂
    simp only [beq_iff_eq] at hm₁ hm₂
    omega
  refine ⟨hlen, hnodup, ?_⟩
  intro d
  unfold K2List
  rw [List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [List.mem_filter] at hm
    simp only [beq_iff_eq] at hm
    have h3 : 3 * (m / 3) = m := by omega
    rw [h3]
    exact L1List_spec.2.2 m |>.mp hm.1
  · intro hd
    refine ⟨3 * d, ?_, by omega⟩
    rw [List.mem_filter]
    exact ⟨L1List_spec.2.2 (3 * d) |>.mpr hd, by simp⟩

/-- **Theorem 4(g):** Exact finite counts of `Layer 0` (`5`), `Layer 1` (`125`), and `K_2` (`41`). -/
theorem theorem4_L0_L1_K2_counts :
    L0List.length = 5 ∧ L1List.length = 125 ∧ K2List.length = 41 :=
  ⟨L0List_spec.1, L1List_spec.1, K2List_spec.1⟩

/-! ## Desert Gap `4 ≤ l(L) ≤ 36` and Exact Minimal `Layer 2` Length `(10^37 - 1) / 9` -/

/-- **Theorem 4(h) (Desert Gap):** No length `L` with `4 ≤ l(L) ≤ 36` lies in the `333`-attractor length set. -/
theorem theorem4_desert_gap (L : Nat) (h4 : 4 ≤ (dec L).length) (h36 : (dec L).length ≤ 36) :
    ¬ InL_dyn L := by
  intro hdyn
  have h1 : IsAllOdd (g L) := hdyn 1
  have hg_bounds : 12 ≤ g L ∧ g L ≤ 108 := by
    unfold g
    omega
  by_cases h99 : g L ≤ 99
  · have hglen2 : (dec (g L)).length = 2 := by
      have hpos : 2 ≤ (dec (g L)).length := by
        by_cases h1lt : (dec (g L)).length = 1
        · have hlt := dec_length_eq_one_iff.mp h1lt
          omega
        · have := dec_length_pos (g L)
          omega
      have hle2 : (dec (g L)).length ≤ 2 := by
        have hpow : 10 ^ ((dec (g L)).length - 1) ≤ g L := pow10_le_of_dec_length h1.1
        by_cases h3ge : 3 ≤ (dec (g L)).length
        · exfalso
          have hpow100 : 10 ^ 2 ≤ 10 ^ ((dec (g L)).length - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have h100val : (10 ^ 2 : Nat) = 100 := by decide
          omega
        · omega
      omega
    have h2 : IsAllOdd (g (g L)) := hdyn 2
    have hg6 : g (g L) = 6 := by
      rw [show g (g L) = 3 * (dec (g L)).length from rfl, hglen2]
    rw [hg6] at h2
    have he6 : countEven (dec 6) = 0 := h2.2
    rw [dec_lt_ten (by decide)] at he6
    exact absurd he6 (by decide)
  · have h100 : 100 ≤ g L := by omega
    have hdiv10 : g L / 10 = 10 := by omega
    have h0mem : 0 ∈ dec (g L) := by
      rw [dec_ge_ten (by omega : 10 ≤ g L), dec_ge_ten (by omega : 10 ≤ g L / 10)]
      rw [hdiv10]
      simp
    have hepos : 1 ≤ countEven (dec (g L)) := countEven_pos_of_mem_even h0mem rfl
    have he0 := h1.2
    omega

/-- Smallest `Layer 2` allowed length `L2min = (10^37 - 1) / 9` (thirty-seven `1`s). -/
def L2min : Nat :=
  fromDigits (List.replicate 37 1)

private theorem rep_ones_allDigits (k : Nat) : AllDigits (List.replicate k 1) := by
  intro d hd
  rw [List.mem_replicate] at hd
  omega

private theorem rep_ones_allOdd (k : Nat) : ∀ d ∈ List.replicate k 1, d % 2 = 1 := by
  intro d hd
  rw [List.mem_replicate] at hd
  omega

private theorem rep_ones_noLeadingZero {k : Nat} (hk : 1 ≤ k) :
    NoLeadingZero (List.replicate k 1) := by
  cases k with
  | zero => omega
  | succ k =>
      rw [List.replicate_succ]
      exact ⟨1, List.replicate k 1, rfl, by omega, by omega⟩

private theorem rep_ones_snoc (k : Nat) :
    List.replicate (k + 1) 1 = List.replicate k 1 ++ [1] := by
  induction k with
  | zero => rfl
  | succ m ihm =>
      conv => lhs; rw [List.replicate_succ, ihm, ← List.cons_append]
      rw [← List.replicate_succ]

theorem L2min_identity : 9 * L2min + 1 = 10 ^ 37 := by
  have hgen : ∀ k : Nat, 9 * fromDigits (List.replicate k 1) + 1 = 10 ^ k := by
    intro k
    induction k with
    | zero => simp [fromDigits]
    | succ k ih =>
        rw [rep_ones_snoc k, fromDigits_append]
        simp only [List.length_singleton, fromDigits_singleton, Nat.pow_succ]
        omega
  exact hgen 37

private theorem rep_ones_mono {a b : Nat} (hab : a ≤ b) :
    fromDigits (List.replicate a 1) ≤ fromDigits (List.replicate b 1) := by
  induction b generalizing a with
  | zero =>
      have ha : a = 0 := by omega
      subst ha
      exact Nat.le_refl 0
  | succ b ih =>
      by_cases hle : a ≤ b
      · rw [rep_ones_snoc b, fromDigits_append]
        simp only [List.length_singleton, Nat.pow_one, fromDigits_singleton]
        have := ih hle
        omega
      · have ha : a = b + 1 := by omega
        subst ha
        exact Nat.le_refl _

/-- **Theorem 4(i) (Exact Minimal `Layer 2` Length):**
    `L2min = (10^37 - 1)/9` lies in `Layer 2`, and every `L > 999` in `InL_dyn` satisfies `L ≥ L2min`. -/
theorem theorem4_min_layer2 :
    Layer 2 L2min ∧ (∀ L : Nat, 999 < L → InL_dyn L → L2min ≤ L) := by
  have hdec37 : dec L2min = List.replicate 37 1 :=
    dec_fromDigits_of_noLeadingZero (rep_ones_allDigits 37) (rep_ones_noLeadingZero (by omega))
  have hodd37 : IsAllOdd L2min := by
    refine ⟨fromDigits_pos_of_noLeadingZero (rep_ones_noLeadingZero (by omega)), ?_⟩
    rw [hdec37, countEven_eq_zero_iff]
    exact rep_ones_allOdd 37
  have hlen37 : (dec L2min).length = 37 := by
    rw [hdec37, List.length_replicate]
  have hg111 : g L2min = 111 := by
    unfold g
    rw [hlen37]
  have h111 : Layer 1 111 := by
    have hdec111 : dec 111 = [1, 1, 1] :=
      dec_of_fromDigits (fun d hd => by simp at hd; omega) ⟨1, [1, 1], rfl, by omega, by omega⟩ rfl
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [hdec111]; decide
    · rw [hdec111]; rfl
  refine ⟨⟨hodd37, hg111 ▸ h111⟩, ?_⟩
  intro L h999 hdyn
  have h4 : 4 ≤ (dec L).length := by
    by_cases hle3 : (dec L).length ≤ 3
    · exfalso
      have hpow := dec_length_lt_pow10 L
      have h1000 : 10 ^ (dec L).length ≤ 10 ^ 3 := Nat.pow_le_pow_right (by omega) hle3
      have h1000val : (10 ^ 3 : Nat) = 1000 := by decide
      omega
    · omega
  have h37 : 37 ≤ (dec L).length := by
    by_cases hle36 : (dec L).length ≤ 36
    · exfalso
      exact theorem4_desert_gap L h4 hle36 hdyn
    · omega
  have hoddL : IsAllOdd L := hdyn 0
  have hge1 : ∀ d ∈ dec L, 1 ≤ d := by
    intro d hd
    have hdodd := (countEven_eq_zero_iff (dec L)).mp hoddL.2 d hd
    omega
  have hmono1 : fromDigits (List.replicate 37 1) ≤ fromDigits (List.replicate (dec L).length 1) :=
    rep_ones_mono h37
  have hmono2 : fromDigits (List.replicate (dec L).length 1) ≤ fromDigits (dec L) :=
    fromDigits_ge_rep_ones hge1
  rw [fromDigits_dec] at hmono2
  exact Nat.le_trans hmono1 hmono2

/-! ## Exact Hitting Times (Theorem 4j) -/

/-- Exact minimal positive hitting times across all layers:
    - `Layer 0`, `l(n) = 3`: `T n = 333` (`1` step, or `0` if `n = 333`)
    - `Layer 0`, `l(n) ∈ {1, 5, 7, 9}`: `T n ≠ 333 ∧ iter T 2 n = 333` (exact `2` steps)
    - `Layer r` (`r ≥ 1`): `iter T (r + 1) n = 999 ∧ iter T (r + 2) n = 333` and `∀ k < r + 2, iter T k n ≠ 333`. -/
theorem theorem4_exact_hitting_time_len3 {n : Nat} (hodd : IsAllOdd n) (hlen : (dec n).length = 3) :
    T n = 333 := by
  have hstep := (lemma_all_odd_step hodd.1 hodd.2).1
  have hdec3 : dec (dec n).length = [3] := by
    rw [hlen]
    exact dec_lt_ten (by decide)
  have hdecT : dec (T n) = [3, 3, 3] := by
    rw [hstep, hdec3]
    rfl
  rw [← fromDigits_dec (T n), hdecT]
  decide

theorem theorem4_exact_hitting_time_layer0_non3 {n : Nat} (hodd : IsAllOdd n)
    (hlen : (dec n).length = 1 ∨ (dec n).length = 5 ∨ (dec n).length = 7 ∨ (dec n).length = 9) :
    T n ≠ 333 ∧ iter T 2 n = 333 := by
  have hL9 : (dec n).length < 10 := by omega
  have hstep := lemma_all_odd_step hodd.1 hodd.2
  have hdecL : dec (dec n).length = [(dec n).length] := dec_lt_ten hL9
  have hne : T n ≠ 333 := by
    intro h333
    have h1 := hstep.1
    rw [h333, dec_333, hdecL] at h1
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
    omega
  have hTodd : IsAllOdd (T n) := by
    refine ⟨T_pos n, ?_⟩
    have hc : countEven [(dec n).length] = 0 := by
      rw [countEven_eq_zero_iff]
      intro d hd
      simp only [List.mem_singleton] at hd
      omega
    rw [hstep.2.1, hdecL, hc]
  have hTlen : (dec (T n)).length = 3 := by
    rw [hstep.2.2, hdecL]
    rfl
  refine ⟨hne, ?_⟩
  change T (T n) = 333
  exact theorem4_exact_hitting_time_len3 hTodd hTlen

private theorem hitting_time_ge_one_aux :
    ∀ (r n : Nat),
      IsAllOdd n →
      Layer (r + 1) (dec n).length →
      iter T (r + 2) n = 999 ∧
      iter T (r + 3) n = 333 ∧
      (∀ k : Nat, k < r + 3 → iter T k n ≠ 333)
  | 0, n, hodd, hL1 => by
      have hlen3 : (dec (dec n).length).length = 3 := hL1.2
      have hL100 : 100 ≤ (dec n).length := layer_ge_two_g_ge_100 hL1
      have hstep1 := lemma_all_odd_step hodd.1 hodd.2
      have hTodd : IsAllOdd (T n) := ⟨T_pos n, by rw [hstep1.2.1, hL1.1.2]⟩
      have hTlen9 : (dec (T n)).length = 9 := by rw [hstep1.2.2, hlen3]
      have hstep2 := lemma_all_odd_step hTodd.1 hTodd.2
      have hdec9 : dec (dec (T n)).length = [9] := by
        rw [hTlen9]
        exact dec_lt_ten (by decide)
      have h2_999 : iter T 2 n = 999 := by
        have hdecT2 : dec (iter T 2 n) = [9, 9, 9] := by
          change dec (T (T n)) = [9, 9, 9]
          rw [hstep2.1, hdec9]
          rfl
        rw [← fromDigits_dec (iter T 2 n), hdecT2]
        decide
      have h3_333 : iter T 3 n = 333 := by
        change T (iter T 2 n) = 333
        rw [h2_999]
        exact theorem4_exact_hitting_time_len3 isAllOdd_999 (by rw [dec_999]; rfl)
      refine ⟨h2_999, h3_333, ?_⟩
      intro k hk
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk3 with rfl | rfl | rfl
      · intro heq; rw [iter_zero] at heq; rw [heq, dec_333] at hL100; simp at hL100
      · intro heq; change T n = 333 at heq; rw [heq, dec_333] at hTlen9; simp at hTlen9
      · rw [h2_999]; decide
  | r + 1, n, hodd, hLr2 => by
      have hstep1 := lemma_all_odd_step hodd.1 hodd.2
      have hLodd : IsAllOdd (dec n).length := hLr2.1
      have hTodd : IsAllOdd (T n) := ⟨T_pos n, by rw [hstep1.2.1, hLodd.2]⟩
      have hTlen : (dec (T n)).length = g (dec n).length := hstep1.2.2
      have hnext : Layer (r + 1) (dec (T n)).length := by
        rw [hTlen]
        exact hLr2.2
      have ih := hitting_time_ge_one_aux r (T n) hTodd hnext
      have hnlen34 : 34 ≤ (dec (dec n).length).length := layer_len_ge_34_of_ge_two hLr2
      refine ⟨?_, ?_, ?_⟩
      · rw [show r + 1 + 2 = (r + 2) + 1 by omega, iter_succ_inner]
        exact ih.1
      · rw [show r + 1 + 3 = (r + 3) + 1 by omega, iter_succ_inner]
        exact ih.2.1
      · intro k hk
        cases k with
        | zero =>
            intro heq
            rw [iter_zero] at heq
            rw [heq, dec_333] at hnlen34
            have h1 : (dec ([3, 3, 3] : List Nat).length).length = 1 := by
              change (dec 3).length = 1
              rw [dec_lt_ten (by decide)]
              rfl
            omega
        | succ k =>
            rw [iter_succ_inner]
            exact ih.2.2 k (by omega)

theorem theorem4_exact_hitting_time_ge_one {r n : Nat} (hr : 1 ≤ r)
    (hodd : IsAllOdd n) (hLr : Layer r (dec n).length) :
    iter T (r + 1) n = 999 ∧ iter T (r + 2) n = 333 ∧
      (∀ k : Nat, k < r + 2 → iter T k n ≠ 333) := by
  have hr' : r = (r - 1) + 1 := by omega
  rw [hr'] at hLr ⊢
  exact hitting_time_ge_one_aux (r - 1) n hodd hLr

end Sisyphus4044
