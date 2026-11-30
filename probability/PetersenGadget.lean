import Std

namespace PetersenGadget

def vertices : List (Fin 9) := List.ofFn id

def edges : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7),
   (3, 8), (4, 6), (4, 7), (5, 7), (5, 8), (6, 8)]

def edge (u v : Fin 9) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

def near (radius : Nat) (u v : Fin 9) : Bool :=
  u == v || match radius with
  | 0 => false
  | n + 1 => vertices.any fun w => edge u w && near n w v

def ports : List (Fin 9) := [0, 3, 4]

def radius (color : Fin 4) : Nat :=
  if color.val < 2 then 1 else color.val

def valid (color : Fin 9 → Fin 4) : Prop :=
  ∀ u v : Fin 9, u ≠ v → color u = color v → near (radius (color u)) u v = false

instance (color : Fin 9 → Fin 4) : Decidable (valid color) :=
  inferInstanceAs (Decidable (∀ u v : Fin 9,
    u ≠ v → color u = color v → near (radius (color u)) u v = false))

def row (data : List (Fin 4)) (v : Fin 9) : Fin 4 := data[v.val]?.getD 0

def witnesses : List (List (Fin 4) × Fin 9 × Fin 9) :=
  [([0,1,2,0,1,3,0,0,1], 4, 0),
   ([0,1,2,0,1,1,0,0,3], 4, 3),
   ([0,1,0,1,0,3,2,1,0], 3, 0),
   ([0,1,0,1,0,1,2,3,0], 3, 4),
   ([1,0,1,0,0,0,1,2,3], 0, 3),
   ([1,0,1,0,0,0,1,3,2], 0, 4)]

def swapLow (c : Fin 4) : Fin 4 :=
  if c = 0 then 1 else if c = 1 then 0 else c

def boundary (color : Fin 9 → Fin 4) (minority mark : Fin 9) (low : Fin 4) : Prop :=
  valid color ∧
  (∀ p : Fin 9, ports.contains p = true →
    color p = (if p = minority then swapLow low else low)) ∧
  (∀ v p : Fin 9, color v = 3 → ports.contains p = true →
    edge v p = true → p = mark)

instance (color : Fin 9 → Fin 4) (minority mark : Fin 9) (low : Fin 4) :
    Decidable (boundary color minority mark low) :=
  inferInstanceAs (Decidable (valid color ∧
    (∀ p : Fin 9, ports.contains p = true →
      color p = (if p = minority then swapLow low else low)) ∧
    (∀ v p : Fin 9, color v = 3 → ports.contains p = true →
      edge v p = true → p = mark)))

def certifies (minority mark : Fin 9) (low : Fin 4) : Bool :=
  witnesses.any fun (data, p, q) =>
    p == minority && q == mark &&
      decide (boundary (fun v => if low = 0 then row data v else swapLow (row data v))
        minority mark low)

set_option maxHeartbeats 0 in
theorem port_witnesses :
    ∀ minority mark : Fin 9, ports.contains minority = true →
      ports.contains mark = true → minority ≠ mark →
      ∀ low : Fin 4, low.val < 2 → certifies minority mark low = true := by
  decide

theorem port_separation :
    ∀ u v : Fin 9, ports.contains u = true → ports.contains v = true →
      u ≠ v → near 2 u v = false := by
  decide

theorem gadget_degrees :
    ∀ v : Fin 9, (vertices.filter (edge v)).length = (if ports.contains v then 2 else 3) := by
  decide

theorem boundary_exists (minority mark : Fin 9) (low : Fin 4)
    (minorityPort : ports.contains minority = true)
    (markPort : ports.contains mark = true) (distinct : minority ≠ mark)
    (lowColor : low.val < 2) :
    ∃ color : Fin 9 → Fin 4, boundary color minority mark low := by
  have certificate := port_witnesses minority mark minorityPort markPort distinct low lowColor
  unfold certifies at certificate
  obtain ⟨⟨data, p, q⟩, _, holds⟩ := List.any_eq_true.mp certificate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
  exact ⟨_, holds.2⟩

theorem near_refl (v : Fin 9) : near 0 v v = true := by
  simp [near]

theorem mem_vertices : ∀ v : Fin 9, v ∈ vertices := by decide

theorem near_step {n : Nat} {u v w : Fin 9} (h : edge u v = true)
    (tail : near n v w = true) : near (n + 1) u w = true := by
  simp only [near, Bool.or_eq_true]
  right
  apply List.any_eq_true.mpr
  exact ⟨v, mem_vertices v, by simp [h, tail]⟩

theorem edge_symm {u v : Fin 9} : edge u v = edge v u := by
  simp [edge, Bool.or_comm]

#print axioms port_witnesses
#print axioms port_separation
#print axioms gadget_degrees

end PetersenGadget
