import PetersenGadget
import PackingAssembly

namespace PetersenExpansion

open PetersenGadget

/-- Boundary data provided by the Euler orientation and the Hall matching.
The type S is the set of base vertices. A port is identified by its gadget index. -/
structure BoundaryData (S : Type) where
  crossing : (S × Fin 9) → (S × Fin 9) → Prop
  minority : S → Fin 9
  mark : S → Fin 9
  low : S → Fin 4
  minority_port : ∀ x, ports.contains (minority x) = true
  mark_port : ∀ x, ports.contains (mark x) = true
  minority_ne_mark : ∀ x, minority x ≠ mark x
  low_color : ∀ x, (low x).val < 2
  cross_symm : ∀ {a b}, crossing a b → crossing b a
  cross_unique : ∀ {a b c}, crossing a b → crossing a c → b = c
  cross_ports : ∀ {a b}, crossing a b →
    ports.contains a.2 = true ∧ ports.contains b.2 = true
  cross_colors : ∀ {a b}, crossing a b →
    (if a.2 = minority a.1 then swapLow (low a.1) else low a.1) ≠
    (if b.2 = minority b.1 then swapLow (low b.1) else low b.1)
  cross_marks : ∀ {a b}, crossing a b → a.2 = mark a.1 → b.2 = mark b.1 → False

variable {S : Type}

def inside (a b : S × Fin 9) : Prop :=
  a.1 = b.1 ∧ edge a.2 b.2 = true

noncomputable def localColor (D : BoundaryData S) (x : S) : Fin 9 → Fin 4 :=
  (boundary_exists (D.minority x) (D.mark x) (D.low x) (D.minority_port x)
    (D.mark_port x) (D.minority_ne_mark x) (D.low_color x)).choose

theorem localBoundary (D : BoundaryData S) (x : S) :
    boundary (localColor D x) (D.minority x) (D.mark x) (D.low x) :=
  (boundary_exists (D.minority x) (D.mark x) (D.low x) (D.minority_port x)
    (D.mark_port x) (D.minority_ne_mark x) (D.low_color x)).choose_spec

theorem low_swap : ∀ c : Fin 4, c.val < 2 → (swapLow c).val < 2 := by decide

theorem color_three : ∀ c : Fin 4, c.val = 3 → c = 3 := by decide

theorem radius_gt_zero : ∀ c : Fin 4, radius c > 0 := by decide

theorem radius_ge_two : ∀ c : Fin 4, 2 ≤ c.val → 2 ≤ radius c := by decide

theorem radius_of_three : radius 3 = 3 := by decide

theorem near_self (n : Nat) (v : Fin 9) : near n v v = true := by
  cases n <;> simp [near]

theorem pieces_color_eq (a b : S × Fin 9) (h : a.1 = b.1) (g : a.2 = b.2) :
    a = b := Prod.ext h g

noncomputable def build (D : BoundaryData S) : PackingAssembly.Pieces (S × Fin 9) where
  inside := inside
  crossing := D.crossing
  port := fun a => ports.contains a.2 = true
  marked := fun a => a.2 = D.mark a.1
  color := fun a => localColor D a.1 a.2
  cross_symm := D.cross_symm
  cross_unique := D.cross_unique
  cross_ports := D.cross_ports
  ports_low := by
    intro a port
    rw [(localBoundary D a.1).2.1 a.2 port]
    split
    · exact low_swap _ (D.low_color a.1)
    · exact D.low_color a.1
  crossing_proper := by
    intro a b h
    have hp := D.cross_ports h
    rw [(localBoundary D a.1).2.1 a.2 hp.1, (localBoundary D b.1).2.1 b.2 hp.2]
    exact D.cross_colors h
  marked_before := by
    intro a b ⟨same, adj⟩ h hp
    have hm := (localBoundary D a.1).2.2 a.2 b.2 (color_three _ h) hp adj
    exact hm.trans (congrArg D.mark same)
  marked_after := by
    intro a b ⟨same, adj⟩ hp h
    have hm := (localBoundary D b.1).2.2 b.2 a.2 (color_three _ h) hp
      (edge_symm ▸ adj)
    exact hm.trans (congrArg D.mark same.symm)
  no_double_mark := D.cross_marks
  inside_proper := by
    intro a b ⟨same, adj⟩ equal
    rw [← same] at equal
    have diff : a.2 ≠ b.2 := by
      intro h
      rw [h] at adj
      have no_loop : ∀ v : Fin 9, edge v v = false := by decide
      simp [no_loop] at adj
    have far := (localBoundary D a.1).1 a.2 b.2 diff equal
    have bound := radius_gt_zero (localColor D a.1 a.2)
    rw [← Nat.succ_pred_eq_of_pos bound, near_step adj (near_self _ b.2)] at far
    cases far
  inside_dist_two := by
    intro a b c ⟨ab, first⟩ ⟨bc, second⟩ high equal
    have ac := ab.trans bc
    rw [← ac] at equal
    apply pieces_color_eq a c ac
    by_cases diff : a.2 = c.2
    · exact diff
    · have far := (localBoundary D a.1).1 a.2 c.2 diff equal
      have bound := radius_ge_two _ high
      have radius_eq : radius (localColor D a.1 a.2) =
          (radius (localColor D a.1 a.2) - 2) + 1 + 1 := by omega
      rw [radius_eq, near_step first (near_step second (near_self _ c.2))] at far
      cases far
  inside_dist_three := by
    intro a b c d ⟨ab, first⟩ ⟨bc, second⟩ ⟨cd, third⟩ high equal
    have ad := (ab.trans bc).trans cd
    rw [← ad] at equal
    apply pieces_color_eq a d ad
    by_cases diff : a.2 = d.2
    · exact diff
    · have far := (localBoundary D a.1).1 a.2 d.2 diff equal
      rw [color_three _ high, radius_of_three,
        near_step first (near_step second (near_step third (near_self 0 d.2)))] at far
      cases far

theorem joined_packing (D : BoundaryData S) {a b : S × Fin 9} {length : Nat}
    (walk : PackingAssembly.Walk (build D) length a b)
    (equal : localColor D a.1 a.2 = localColor D b.1 b.2)
    (bound : length ≤ radius (localColor D a.1 a.2)) :
    a = b :=
  PackingAssembly.packing (build D) walk equal bound

#print axioms joined_packing

end PetersenExpansion
