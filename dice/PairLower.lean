import PairGames
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

namespace PairGames

open Finset

theorem largestPair (value : Fin 5 → Nat) :
    ∃ i j : Fin 5, i < j ∧ ∀ k : Fin 5, k ≠ i → k ≠ j →
      value k ≤ value i ∧ value k ≤ value j := by
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ value (by simp)
  have hnonempty : (Finset.univ.erase u : Finset (Fin 5)).Nonempty := by
    refine ⟨u + 1, ?_⟩
    simp
    omega
  obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image (Finset.univ.erase u) value hnonempty
  have hvne := Finset.ne_of_mem_erase hv
  rcases lt_or_gt_of_ne hvne with hlt | hgt
  · exact ⟨v, u, hlt, fun k _ ku => ⟨hvmax k (by simp [ku]), hu k (by simp)⟩⟩
  · exact ⟨u, v, hgt, fun k ku _ => ⟨hu k (by simp), hvmax k (by simp [ku])⟩⟩

def outcomes {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

theorem mem_outcomes {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x, y) ∈ outcomes xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [outcomes, List.mem_flatMap, List.mem_map]

theorem count_outcomes {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) :
    (outcomes xs ys).countP (fun xy => p xy.1 && q xy.2) =
      xs.countP p * ys.countP q := by
  induction xs with
  | nil => simp [outcomes]
  | cons x xs ih =>
    rw [show outcomes (x :: xs) ys =
        (ys.map fun y => (x, y)) ++ outcomes xs ys by simp [outcomes],
      List.countP_append, List.countP_map, ih]
    by_cases h : p x <;> simp [Function.comp_def, h, Nat.add_mul, Nat.add_comm]

theorem length_outcomes {α β : Type} (xs : List α) (ys : List β) :
    (outcomes xs ys).length = xs.length * ys.length := by
  have h := count_outcomes xs ys (fun _ => true) (fun _ => true)
  simpa using h

theorem length_scores (op : Nat → Nat → Nat) (a b : Die) :
    (scores op a b).length = a.length * b.length := by
  change (a.flatMap _).length = _
  induction a with
  | nil => simp
  | cons a as ih =>
    simp [ih, Nat.succ_mul, Nat.add_comm]

theorem mem_scores {op : Nat → Nat → Nat} {a b : Die} {z : Nat} :
    z ∈ scores op a b ↔ ∃ x ∈ a, ∃ y ∈ b, op x y = z := by
  simp [scores]

def winning (xy : Nat × Nat) : Bool := xy.2 < xy.1

theorem count_winning (xs ys : Die) :
    (outcomes xs ys).countP winning = xs.foldl (fun acc x => acc + ys.countP (· < x)) 0 := by
  have hfold (start : Nat) :
      xs.foldl (fun acc x => acc + ys.countP (· < x)) start =
      start + (outcomes xs ys).countP winning := by
    induction xs generalizing start with
    | nil => simp [outcomes]
    | cons x xs ih =>
      rw [List.foldl_cons, ih, show outcomes (x :: xs) ys =
        (ys.map fun y => (x, y)) ++ outcomes xs ys by simp [outcomes]]
      simp [List.countP_map, Function.comp_def, winning, Nat.add_assoc]
  simpa using (hfold 0).symm

theorem wins_count (op : Nat → Nat → Nat) (a b c d : Die) :
    wins op a b c d = (outcomes (scores op a b) (scores op c d)).countP winning :=
  (count_winning _ _).symm

theorem count_scores (op : Nat → Nat → Nat) (a b : Die)
    (p q : Nat → Bool) (r : Nat → Bool)
    (h : ∀ x ∈ a, ∀ y ∈ b, r (op x y) → p x ∧ q y) :
    (scores op a b).countP r ≤ a.countP p * b.countP q := by
  have hm : scores op a b = (outcomes a b).map (fun xy => op xy.1 xy.2) := by
    simp [scores, outcomes, List.map_flatMap, List.map_map, Function.comp_def]
  rw [hm, List.countP_map, ← count_outcomes]
  apply List.countP_mono_left
  rintro ⟨x, y⟩ hxy htrue
  have hmem := mem_outcomes.mp hxy
  simpa only [Function.comp_apply, Bool.and_eq_true] using h x hmem.1 y hmem.2 htrue

theorem countP_le_pred_of_counterexample {xs : Die} {p : Nat → Bool} {z : Nat}
    (hz : z ∈ xs) (fails : p z = false) :
    xs.countP p ≤ xs.length - 1 := by
  have hsome : 0 < xs.countP (fun a => ¬p a) := by
    simp only [List.countP_pos_iff]
    exact ⟨z, hz, by simp [fails]⟩
  have htotal := List.length_eq_countP_add_countP p (l := xs)
  omega

theorem wins_max_bound (a b c d : Die) (hc : c ≠ []) (hd : d ≠ []) (t : Nat)
    (a_le : ∀ x ∈ a, x ≤ t) (b_le : ∀ x ∈ b, x ≤ t)
    (tc : t ≤ c.max hc) (td : t ≤ d.max hd) :
    wins max a b c d ≤ (a.length * b.length) * ((c.length - 1) * (d.length - 1)) := by
  have hcount : (scores max c d).countP (· < t) ≤ (c.length - 1) * (d.length - 1) := by
    apply le_trans (count_scores max c d (· < t) (· < t) (· < t) ?_)
    · exact Nat.mul_le_mul
        (countP_le_pred_of_counterexample (List.max_mem hc) (by simp [Nat.not_lt.mpr tc]))
        (countP_le_pred_of_counterexample (List.max_mem hd) (by simp [Nat.not_lt.mpr td]))
    · intro x _ y _ hxy
      have h := of_decide_eq_true hxy
      exact ⟨decide_eq_true (lt_of_le_of_lt (le_max_left x y) h),
        decide_eq_true (lt_of_le_of_lt (le_max_right x y) h)⟩
  rw [wins_count]
  refine le_trans ?_ (Nat.mul_le_mul_left (a.length * b.length) hcount)
  -- Each winning roll comes from an opposing score strictly below t.
  have count := count_outcomes (scores max a b) (scores max c d) (fun _ => true) (· < t)
  simp only [List.countP_true, Bool.true_and] at count
  rw [← length_scores max, ← count]
  apply List.countP_mono_left
  rintro ⟨x, y⟩ hxy hwin
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_scores.mp (mem_outcomes.mp hxy).1
  exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hwin) (max_le (a_le r hr) (b_le s hs)))

theorem wins_min_bound (a b c d : Die) (ha : a ≠ []) (hb : b ≠ []) (t : Nat)
    (c_ge : ∀ x ∈ c, t ≤ x) (d_ge : ∀ x ∈ d, t ≤ x)
    (ta : a.min ha ≤ t) (tb : b.min hb ≤ t) :
    wins min a b c d ≤ ((a.length - 1) * (b.length - 1)) * (c.length * d.length) := by
  have hcount : (scores min a b).countP (t < ·) ≤ (a.length - 1) * (b.length - 1) := by
    apply le_trans (count_scores min a b (t < ·) (t < ·) (t < ·) ?_)
    · exact Nat.mul_le_mul
        (countP_le_pred_of_counterexample (List.min_mem ha) (by simp [Nat.not_lt.mpr ta]))
        (countP_le_pred_of_counterexample (List.min_mem hb) (by simp [Nat.not_lt.mpr tb]))
    · intro x _ y _ hxy
      have h := of_decide_eq_true hxy
      exact ⟨decide_eq_true (lt_of_lt_of_le h (min_le_left x y)),
        decide_eq_true (lt_of_lt_of_le h (min_le_right x y))⟩
  rw [wins_count]
  refine le_trans ?_ (Nat.mul_le_mul_right (c.length * d.length) hcount)
  have count := count_outcomes (scores min a b) (scores min c d) (t < ·) (fun _ => true)
  simp only [List.countP_true, Bool.and_true] at count
  rw [← length_scores min, ← count]
  apply List.countP_mono_left
  rintro ⟨x, y⟩ hxy hwin
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_scores.mp (mem_outcomes.mp hxy).2
  exact decide_eq_true (lt_of_le_of_lt (le_min (c_ge r hr) (d_ge s hs)) (of_decide_eq_true hwin))

def EqualSides (pool : Pool) (d : Nat) : Prop :=
  ∀ i, (pool i).length = d

theorem die_nonempty {pool : Pool} {d : Nat} (lengths : EqualSides pool d) (positive : 0 < d)
    (i : Fin 5) : pool i ≠ [] := by
  intro h
  have empty := lengths i
  rw [h] at empty
  simp at empty
  omega

theorem small_extreme_count {d : Nat} (bound : d ≤ 3) :
    2 * ((d * d) * ((d - 1) * (d - 1))) ≤ d * d * d * d := by
  have sizes : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases sizes with h | h | h | h <;> subst d <;> decide

theorem maximum_no_winning_reply {pool : Pool} {d : Nat}
    (lengths : EqualSides pool d) (bound : d ≤ 3) :
    ¬ CanAnswer max pool := by
  intro canAnswer
  by_cases positive : 0 < d
  · let value := fun i => (pool i).max (die_nonempty lengths positive i)
    obtain ⟨i, j, hij, top⟩ := largestPair value
    obtain ⟨k, l, _, hki, hkj, hli, hlj, win⟩ := canAnswer i j hij
    have kt := top k hki hkj
    have lt := top l hli hlj
    let t := max (value k) (value l)
    have hw := wins_max_bound (pool k) (pool l) (pool i) (pool j)
      (die_nonempty lengths positive i) (die_nonempty lengths positive j) t
      (fun x hx => (List.le_max_of_mem hx).trans (le_max_left _ _))
      (fun x hx => (List.le_max_of_mem hx).trans (le_max_right _ _))
      (max_le kt.1 lt.1) (max_le kt.2 lt.2)
    rw [lengths k, lengths l, lengths i, lengths j] at hw win
    exact (not_lt_of_ge ((Nat.mul_le_mul_left 2 hw).trans (small_extreme_count bound))) win
  · have hd : d = 0 := by omega
    obtain ⟨k, l, _, _, _, _, _, win⟩ := canAnswer 0 1 (by decide)
    have empty : ∀ i, pool i = [] := fun i => List.length_eq_zero_iff.mp ((lengths i).trans hd)
    simp [empty, wins, scores] at win

theorem minimum_no_winning_reply {pool : Pool} {d : Nat}
    (lengths : EqualSides pool d) (bound : d ≤ 3) :
    ¬ CanAnswer min pool := by
  intro canAnswer
  by_cases positive : 0 < d
  · let value := fun i => (pool i).min (die_nonempty lengths positive i)
    obtain ⟨i, j, hij, top⟩ := largestPair value
    obtain ⟨k, l, _, hki, hkj, hli, hlj, win⟩ := canAnswer i j hij
    have kt := top k hki hkj
    have lt := top l hli hlj
    let t := min (value i) (value j)
    have hw := wins_min_bound (pool k) (pool l) (pool i) (pool j)
      (die_nonempty lengths positive k) (die_nonempty lengths positive l) t
      (fun x hx => (min_le_left _ _).trans (List.min_le_of_mem hx))
      (fun x hx => (min_le_right _ _).trans (List.min_le_of_mem hx))
      (le_min kt.1 kt.2) (le_min lt.1 lt.2)
    rw [lengths k, lengths l, lengths i, lengths j] at hw win
    rw [Nat.mul_comm] at hw
    exact (not_lt_of_ge ((Nat.mul_le_mul_left 2 hw).trans (small_extreme_count bound))) win
  · have hd : d = 0 := by omega
    obtain ⟨k, l, _, _, _, _, _, win⟩ := canAnswer 0 1 (by decide)
    have empty : ∀ i, pool i = [] := fun i => List.length_eq_zero_iff.mp ((lengths i).trans hd)
    simp [empty, wins, scores] at win

def twiceCenter (a : Die) : Nat := if a.length = 1 then 2 * a.sum else a.sum

theorem mirror_die (a : Die) (positive : 0 < a.length) (small : a.length ≤ 2) :
    (a.map fun x => twiceCenter a - x).Perm a := by
  rcases a with _ | ⟨x, xs⟩
  · simp at positive
  rcases xs with _ | ⟨y, ys⟩
  · simp [twiceCenter, Nat.two_mul]
  have hnil : ys = [] := by
    apply List.length_eq_zero_iff.mp
    simp only [List.length_cons] at small
    omega
  subst ys
  simpa [twiceCenter, Nat.add_comm] using List.Perm.swap x y []

theorem face_le_sum {a : Die} {x : Nat} (hx : x ∈ a) : x ≤ a.sum := by
  induction a with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl | hr
    · omega
    · have := ih hr
      omega

theorem face_le_center {a : Die} {x : Nat} (hx : x ∈ a) : x ≤ twiceCenter a := by
  have := face_le_sum hx
  unfold twiceCenter
  split <;> omega

theorem outcomes_map {α β γ δ : Type} (xs : List α) (ys : List β)
    (f : α → γ) (g : β → δ) :
    outcomes (xs.map f) (ys.map g) = (outcomes xs ys).map (fun p => (f p.1, g p.2)) := by
  simp [outcomes, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem outcomes_perm {α β : Type} {a a' : List α} {b b' : List β}
    (ha : a.Perm a') (hb : b.Perm b') : (outcomes a b).Perm (outcomes a' b') := by
  apply (ha.flatMap_right _).trans
  clear ha
  induction a' with
  | nil => rfl
  | cons x xs ih =>
    simpa only [outcomes, List.flatMap_cons] using (hb.map fun y => (x, y)).append ih

theorem scores_as_outcomes (op : Nat → Nat → Nat) (a b : Die) :
    scores op a b = (outcomes a b).map (fun xy => op xy.1 xy.2) := by
  simp [scores, outcomes, List.map_flatMap, List.map_map, Function.comp_def]

theorem score_le_center {a b : Die} {x : Nat} (hx : x ∈ scores (· + ·) a b) :
    x ≤ twiceCenter a + twiceCenter b := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_scores.mp hx
  exact Nat.add_le_add (face_le_center hu) (face_le_center hv)

theorem mirror_scores {a b : Die} (ha : 0 < a.length) (hb : 0 < b.length)
    (sa : a.length ≤ 2) (sb : b.length ≤ 2) :
    ((scores (· + ·) a b).map (fun x => twiceCenter a + twiceCenter b - x)).Perm
      (scores (· + ·) a b) := by
  have perm := (outcomes_perm (mirror_die a ha sa) (mirror_die b hb sb)).map
    (fun xy => xy.1 + xy.2)
  rw [outcomes_map, List.map_map] at perm
  simp only [scores_as_outcomes, List.map_map]
  change ((outcomes a b).map _).Perm ((outcomes a b).map _) at perm
  refine (List.Perm.of_eq ?_).trans perm
  apply List.map_congr_left
  rintro ⟨x, y⟩ hxy
  have h := mem_outcomes.mp hxy
  have hx := face_le_center h.1
  have hy := face_le_center h.2
  simp only [Function.comp_def]
  omega

theorem wins_sum_bound {a b c d : Die}
    (ha : 0 < a.length) (hb : 0 < b.length) (hc : 0 < c.length) (hd : 0 < d.length)
    (sa : a.length ≤ 2) (sb : b.length ≤ 2) (sc : c.length ≤ 2) (sd : d.length ≤ 2)
    (center_le : twiceCenter a + twiceCenter b ≤ twiceCenter c + twiceCenter d) :
    2 * wins (· + ·) a b c d ≤ a.length * b.length * c.length * d.length := by
  rw [wins_count]
  let table := outcomes (scores (· + ·) a b) (scores (· + ·) c d)
  change 2 * table.countP winning ≤ _
  let mirror := fun (xy : Nat × Nat) =>
    (twiceCenter a + twiceCenter b - xy.1, twiceCenter c + twiceCenter d - xy.2)
  have same : (table.map mirror).Perm table := by
    unfold table mirror
    rw [← outcomes_map]
    exact outcomes_perm (mirror_scores ha hb sa sb) (mirror_scores hc hd sc sd)
  have counts : table.countP winning = table.countP (winning ∘ mirror) := by
    simpa only [List.countP_map] using (same.countP_eq winning).symm
  have bound : table.countP (winning ∘ mirror) ≤ table.countP (fun p => ¬ winning p) := by
    apply List.countP_mono_left
    rintro ⟨x, y⟩ hxy hmirror
    have hmem := mem_outcomes.mp hxy
    have hx := score_le_center hmem.1
    have hy := score_le_center hmem.2
    simp only [Function.comp_apply, mirror, winning, decide_eq_true_eq]
      at hmirror ⊢
    omega
  have total := List.length_eq_countP_add_countP winning (l := table)
  have hlen :
      table.length = a.length * b.length * c.length * d.length := by
    simp [table, length_outcomes, length_scores, Nat.mul_assoc]
  rw [← hlen]
  omega

theorem mean_no_winning_reply {pool : Pool} {d : Nat}
    (lengths : EqualSides pool d) (bound : d ≤ 2) :
    ¬ CanAnswer (· + ·) pool := by
  intro canAnswer
  by_cases positive : 0 < d
  · obtain ⟨i, j, hij, top⟩ := largestPair (fun x => twiceCenter (pool x))
    obtain ⟨k, l, _, hki, hkj, hli, hlj, win⟩ := canAnswer i j hij
    have pos x : 0 < (pool x).length := lengths x ▸ positive
    have size x : (pool x).length ≤ 2 := lengths x ▸ bound
    have centers := Nat.add_le_add (top k hki hkj).1 (top l hli hlj).2
    exact (not_lt_of_ge (wins_sum_bound (pos k) (pos l) (pos i) (pos j)
      (size k) (size l) (size i) (size j) centers)) win
  · have hd : d = 0 := by omega
    obtain ⟨k, l, _, _, _, _, _, win⟩ := canAnswer 0 1 (by decide)
    have empty : ∀ i, pool i = [] := fun i => List.length_eq_zero_iff.mp ((lengths i).trans hd)
    simp [empty, wins, scores] at win

theorem sharp_sides_mean :
    (∃ pool : Pool, EqualSides pool 3 ∧ CanAnswer (· + ·) pool) ∧
      ∀ d < 3, ¬ ∃ pool : Pool, EqualSides pool d ∧ CanAnswer (· + ·) pool := by
  refine ⟨⟨sumPool, by unfold EqualSides; decide, mean_winning_reply⟩, ?_⟩
  rintro d small ⟨pool, sides, wins⟩
  exact mean_no_winning_reply sides (by omega) wins

theorem sharp_sides_maximum :
    (∃ pool : Pool, EqualSides pool 4 ∧ CanAnswer max pool) ∧
      ∀ d < 4, ¬ ∃ pool : Pool, EqualSides pool d ∧ CanAnswer max pool := by
  refine ⟨⟨maxPool, by unfold EqualSides; decide, maximum_winning_reply⟩, ?_⟩
  rintro d small ⟨pool, sides, wins⟩
  exact maximum_no_winning_reply sides (by omega) wins

theorem sharp_sides_minimum :
    (∃ pool : Pool, EqualSides pool 4 ∧ CanAnswer min pool) ∧
      ∀ d < 4, ¬ ∃ pool : Pool, EqualSides pool d ∧ CanAnswer min pool := by
  refine ⟨⟨minPool, by unfold EqualSides; decide, minimum_winning_reply⟩, ?_⟩
  rintro d small ⟨pool, sides, wins⟩
  exact minimum_no_winning_reply sides (by omega) wins

#print axioms sharp_sides_mean
#print axioms sharp_sides_maximum
#print axioms sharp_sides_minimum

end PairGames
