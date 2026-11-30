import Std

namespace PackingAssembly

/-- The crossing edges form a matching of ports. Only marked ports may touch an
internal vertex of color 3,
and a crossing edge cannot have two marks. -/
structure Pieces (V : Type) where
  inside : V → V → Prop
  crossing : V → V → Prop
  port : V → Prop
  marked : V → Prop
  color : V → Fin 4
  cross_symm : ∀ {a b}, crossing a b → crossing b a
  cross_unique : ∀ {a b c}, crossing a b → crossing a c → b = c
  cross_ports : ∀ {a b}, crossing a b → port a ∧ port b
  ports_low : ∀ {a}, port a → (color a).val < 2
  crossing_proper : ∀ {a b}, crossing a b → color a ≠ color b
  marked_before : ∀ {a b}, inside a b → (color a).val = 3 → port b → marked b
  marked_after : ∀ {a b}, inside a b → port a → (color b).val = 3 → marked a
  no_double_mark : ∀ {a b}, crossing a b → marked a → marked b → False
  inside_proper : ∀ {a b}, inside a b → color a ≠ color b
  inside_dist_two : ∀ {a b c}, inside a b → inside b c →
    2 ≤ (color a).val → color a = color c → a = c
  inside_dist_three : ∀ {a b c d}, inside a b → inside b c → inside c d →
    (color a).val = 3 → color a = color d → a = d

def Adj {V : Type} (P : Pieces V) (a b : V) : Prop :=
  P.inside a b ∨ P.crossing a b

variable {V : Type} (P : Pieces V)

theorem distance_one {a b : V} (edge : Adj P a b) : P.color a ≠ P.color b := by
  rcases edge with h | h
  · exact P.inside_proper h
  · exact P.crossing_proper h

theorem distance_two {a b c : V} (first : Adj P a b) (second : Adj P b c)
    (high : 2 ≤ (P.color a).val) (equal : P.color a = P.color c) :
    a = c := by
  have highEnd : 2 ≤ (P.color c).val := equal ▸ high
  rcases first with h₁ | h₁ <;> rcases second with h₂ | h₂
  · exact P.inside_dist_two h₁ h₂ high equal
  · have low := P.ports_low (P.cross_ports h₂).2
    omega
  · have low := P.ports_low (P.cross_ports h₁).1
    omega
  · exact P.cross_unique (P.cross_symm h₁) h₂

theorem distance_three {a b c d : V} (first : Adj P a b) (second : Adj P b c)
    (third : Adj P c d) (high : (P.color a).val = 3) (equal : P.color a = P.color d) :
    a = d := by
  have highEnd : (P.color d).val = 3 := equal ▸ high
  rcases first with h₁ | h₁
  · rcases third with h₃ | h₃
    · rcases second with h₂ | h₂
      · exact P.inside_dist_three h₁ h₂ h₃ high equal
      · obtain ⟨left, right⟩ := P.cross_ports h₂
        exact (P.no_double_mark h₂ (P.marked_before h₁ high left)
          (P.marked_after h₃ right highEnd)).elim
    · have low := P.ports_low (P.cross_ports h₃).2
      omega
  · have low := P.ports_low (P.cross_ports h₁).1
    omega

/-- Walks of specified length, with recurrences at their first edge. -/
inductive Walk {V : Type} (P : Pieces V) : Nat → V → V → Prop
  | nil (u : V) : Walk P 0 u u
  | step {n u v w} : Adj P u v → Walk P n v w → Walk P (n + 1) u w

def Fin.radius (c : Fin 4) : Nat := if c.val < 2 then 1 else c.val

theorem packing {a b : V} {n : Nat} (path : Walk P n a b)
    (equal : P.color a = P.color b) (bound : n ≤ Fin.radius (P.color a)) :
    a = b := by
  cases path with
  | nil => rfl
  | step first tail =>
    cases tail with
    | nil => exact (distance_one P first equal).elim
    | step second tail =>
      cases tail with
      | nil =>
        exact distance_two P first second (by simp [Fin.radius] at bound; split at bound <;> omega) equal
      | step third tail =>
        cases tail with
        | nil =>
          exact distance_three P first second third (by simp [Fin.radius] at bound; split at bound <;> omega) equal
        | step fourth tail =>
          simp [Fin.radius] at bound
          split at bound <;> omega

#print axioms PackingAssembly.packing

end PackingAssembly
