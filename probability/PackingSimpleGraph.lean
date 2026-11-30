import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import PackingOrientation

namespace PackingSimpleGraph

open PetersenGadget PackingPortGraph

variable {S : Type}

abbrev Port := {p // p ∈ portSet}

abbrev PortBijections (H : SimpleGraph S) :=
  ∀ x : S, H.neighborSet x ≃ Port

noncomputable def cubicPortBijections [Fintype S] (H : SimpleGraph S)
    [DecidableRel H.Adj] (cubic : ∀ x, H.degree x = 3) : PortBijections H :=
  fun x => Fintype.equivOfCardEq (by
    rw [SimpleGraph.card_neighborSet_eq_degree, cubic, Fintype.card_coe, port_card])

def crossing (H : SimpleGraph S) (port : PortBijections H)
    (a b : S × Fin 9) : Prop :=
  ∃ h : H.Adj a.1 b.1, (port a.1 ⟨b.1, h⟩).val = a.2 ∧
    (port b.1 ⟨a.1, h.symm⟩).val = b.2

def fromSimpleGraph (H : SimpleGraph S) (port : PortBijections H) : PortGraph S where
  crossing := crossing H port
  symm := by
    rintro a b ⟨h, hp, hq⟩
    exact ⟨h.symm, hq, hp⟩
  unique := by
    rintro a b c ⟨hab, hpa, hpb⟩ ⟨hac, hqa, hqc⟩
    have hs : (⟨b.1, hab⟩ : H.neighborSet a.1) = ⟨c.1, hac⟩ :=
      (port a.1).injective (Subtype.ext (hpa.trans hqa.symm))
    have eq := congrArg Subtype.val hs
    have heq : b.2 = c.2 := by
      rcases b with ⟨y, p⟩
      rcases c with ⟨z, q⟩
      change y = z at eq
      subst z
      exact hpb.symm.trans hqc
    exact Prod.ext eq heq
  endpoints := by
    rintro a b ⟨h, hp, hq⟩
    constructor
    · rw [← hp]
      exact (mem_ports _).1 (port a.1 ⟨b.1, h⟩).property
    · rw [← hq]
      exact (mem_ports _).1 (port b.1 ⟨a.1, h.symm⟩).property
  other := by
    rintro a b ⟨h, _, _⟩ heq
    exact H.ne_of_adj h heq
  exists_partner := by
    intro a ha
    let p : Port := ⟨a.2, (mem_ports a.2).2 ha⟩
    let neighbor := (port a.1).symm p
    let b := (neighbor.val, (port neighbor.val ⟨a.1, neighbor.property.symm⟩).val)
    refine ⟨b, neighbor.property, ?_, rfl⟩
    exact congrArg Subtype.val ((port a.1).apply_symm_apply p)

def ExpansionAdj (G : PortGraph S) (a b : S × Fin 9) : Prop :=
  PetersenExpansion.inside a b ∨ G.crossing a b

inductive ExpansionWalk (G : PortGraph S) : Nat → (S × Fin 9) → (S × Fin 9) → Prop
  | nil (u : S × Fin 9) : ExpansionWalk G 0 u u
  | step {n u v w} : ExpansionAdj G u v → ExpansionWalk G n v w → ExpansionWalk G (n + 1) u w

theorem oriented_expansion_packing [Fintype S] [DecidableEq S]
    {G : PortGraph S} (O : Orientation G) :
    ∃ color : S × Fin 9 → Fin 4,
      ∀ {a b : S × Fin 9} {length : Nat},
        ExpansionWalk G length a b →
        color a = color b → length ≤ radius (color a) → a = b := by
  obtain ⟨color, packing⟩ := oriented_port_packing O
  refine ⟨color, ?_⟩
  have lift {a b : S × Fin 9} {n : Nat} (walk : ExpansionWalk G n a b) :
      PackingAssembly.Walk (PetersenExpansion.build (boundaryData O)) n a b := by
    induction walk with
    | nil u => exact .nil u
    | step edge _ ih => exact .step edge ih
  intro a b length walk equal bound
  exact packing (lift walk) equal bound

def expansion (G : PortGraph S) : SimpleGraph (S × Fin 9) where
  Adj := ExpansionAdj G
  symm := ⟨fun a b h => h.elim
    (fun hab => Or.inl ⟨hab.1.symm, edge_symm ▸ hab.2⟩)
    (fun hab => Or.inr (G.symm hab))⟩
  loopless := ⟨fun a h => h.elim
    (fun haa => by
      have hloop : ∀ p : Fin 9, edge p p = false := by decide
      have ha := haa.2
      rw [hloop] at ha
      cases ha)
    (fun haa => G.other haa rfl)⟩

theorem expansion_walk (G : PortGraph S) {a b : S × Fin 9}
    (w : (expansion G).Walk a b) : ExpansionWalk G w.length a b := by
  induction w with
  | nil => exact .nil _
  | cons h _ ih => exact .step h ih

/-- The Petersen expansion of any finite cubic port graph admits a
(1,1,2,3)-packing coloring. Disconnected pairs have extended distance infinity. -/
theorem expansion_packing [Fintype S] [DecidableEq S] (G : PortGraph S) :
    ∃ color : S × Fin 9 → Fin 4, ∀ a b, a ≠ b → color a = color b →
      (radius (color a) : ℕ∞) < (expansion G).edist a b := by
  obtain ⟨O⟩ := orientation_exists G
  obtain ⟨color, packing⟩ := oriented_expansion_packing O
  refine ⟨color, ?_⟩
  intro a b distinct equal
  apply lt_of_not_ge
  intro close
  have finite : (expansion G).edist a b ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) close
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top finite
  rw [← hw] at close
  exact distinct (packing (expansion_walk G w) equal (ENat.natCast_le_natCast.mp close))

theorem simpleGraph_expansion_packing [Fintype S] (H : SimpleGraph S)
    (port : PortBijections H) :
    ∃ color : S × Fin 9 → Fin 4, ∀ a b, a ≠ b → color a = color b →
      (radius (color a) : ℕ∞) < (expansion (fromSimpleGraph H port)).edist a b := by
  classical
  exact expansion_packing (fromSimpleGraph H port)

theorem cubicGraph_expansion_packing [Fintype S] (H : SimpleGraph S)
    [DecidableRel H.Adj] (cubic : ∀ x, H.degree x = 3) :
    ∃ color : S × Fin 9 → Fin 4, ∀ a b, a ≠ b → color a = color b →
      (radius (color a) : ℕ∞) <
        (expansion (fromSimpleGraph H (cubicPortBijections H cubic))).edist a b :=
  simpleGraph_expansion_packing H (cubicPortBijections H cubic)

#print axioms simpleGraph_expansion_packing
#print axioms cubicGraph_expansion_packing

end PackingSimpleGraph
