import Std

/-! Four independent, equiprobable rolls in Purcell's disjoint-pair game.
An outcome is counted only when the responding pair wins strictly. -/
namespace PairGames

abbrev Die := List Nat
abbrev Pool := Fin 5 → Die

def scores (op : Nat → Nat → Nat) (a b : Die) : List Nat :=
  a.flatMap fun x => b.map (op x)

def wins (op : Nat → Nat → Nat) (a b c d : Die) : Nat :=
  (scores op a b).foldl (fun acc x => acc + (scores op c d).countP (· < x)) 0

def Reply (op : Nat → Nat → Nat) (pool : Pool) (i j k l : Fin 5) : Prop :=
  k < l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
    (pool k).length * (pool l).length * (pool i).length * (pool j).length <
      2 * wins op (pool k) (pool l) (pool i) (pool j)

def CanAnswer (op : Nat → Nat → Nat) (pool : Pool) : Prop :=
  ∀ i j : Fin 5, i < j → ∃ k l : Fin 5, Reply op pool i j k l

def sumPool : Pool := fun i => #[
  [7,79,93], [22,48,92], [13,80,86], [6,83,94], [49,59,85]][i.val]!

def maxPool : Pool := fun i => #[
  [8,10,12,18], [5,9,11,19], [6,7,15,17], [4,13,14,16], [1,2,3,20]][i.val]!

def minPool : Pool := fun i => #[
  [1,14,17,20], [4,7,8,18], [2,12,13,15], [5,9,10,11], [3,6,16,19]][i.val]!

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mean_winning_reply : CanAnswer (· + ·) sumPool := by
  unfold CanAnswer Reply
  decide

theorem maximum_winning_reply : CanAnswer max maxPool := by
  unfold CanAnswer Reply
  decide

theorem minimum_winning_reply : CanAnswer min minPool := by
  unfold CanAnswer Reply
  decide

#print axioms mean_winning_reply
#print axioms maximum_winning_reply
#print axioms minimum_winning_reply
end PairGames
