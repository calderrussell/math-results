import Mathlib.Data.Sym.Sym2
import PetersenExpansion
import PackingMarks

namespace PackingPortGraph

open PetersenGadget Finset

/-- A cubic incidence structure represented by the matching of its ports.
Crossing partners belong to different base vertices. -/
structure PortGraph (S : Type) where
  crossing : (S × Fin 9) → (S × Fin 9) → Prop
  symm : ∀ {a b}, crossing a b → crossing b a
  unique : ∀ {a b c}, crossing a b → crossing a c → b = c
  endpoints : ∀ {a b}, crossing a b →
    ports.contains a.2 = true ∧ ports.contains b.2 = true
  other : ∀ {a b}, crossing a b → a.1 ≠ b.1
  exists_partner : ∀ a, ports.contains a.2 = true → ∃ b, crossing a b

/-- The orientation is encoded as opposite Boolean labels on each base edge,
with both Boolean labels present at every vertex. -/
structure Orientation {S : Type} (G : PortGraph S) where
  label : S × Fin 9 → Bool
  opposite : ∀ {a b}, G.crossing a b → label a ≠ label b
  mixed : ∀ x, ∃ p q, ports.contains p = true ∧ ports.contains q = true ∧
    label (x, p) = false ∧ label (x, q) = true

def portSet : Finset (Fin 9) := {0, 3, 4}

theorem mem_ports : ∀ v : Fin 9, v ∈ portSet ↔ ports.contains v = true := by
  decide

theorem port_cases : ∀ v : Fin 9, v ∈ portSet → v = 0 ∨ v = 3 ∨ v = 4 := by decide

theorem port_card : portSet.card = 3 := by decide

def indexColor (b : Bool) : Fin 4 := if b then 1 else 0

theorem indexColor_low : ∀ b, (indexColor b).val < 2 := by decide

theorem indexColor_neg : ∀ b, indexColor (!b) = swapLow (indexColor b) := by decide

theorem indexColor_inj : ∀ a b, indexColor a = indexColor b → a = b := by decide

theorem three_bits :
    ∀ a b c : Bool, ¬(a = b ∧ b = c) →
      ∃ (p : Fin 9) (low : Bool), p ∈ portSet ∧
        a = (if (0 : Fin 9) = p then !low else low) ∧
        b = (if (3 : Fin 9) = p then !low else low) ∧
        c = (if (4 : Fin 9) = p then !low else low) := by
  decide

theorem minority_data {S : Type} {G : PortGraph S} (O : Orientation G) (x : S) :
    ∃ (p : Fin 9) (low : Bool), p ∈ portSet ∧
      ∀ q, q ∈ portSet → O.label (x, q) = (if q = p then !low else low) := by
  apply Exists.elim (O.mixed x)
  rintro p ⟨q, hp, hq, pfalse, qtrue⟩
  have pm := (mem_ports p).2 hp
  have qm := (mem_ports q).2 hq
  have hne : ¬(O.label (x, 0) = O.label (x, 3) ∧
      O.label (x, 3) = O.label (x, 4)) := by
    rintro ⟨h03, h34⟩
    rcases port_cases p pm with eq|eq|eq <;> rw [eq] at pfalse <;>
      rcases port_cases q qm with eq|eq|eq <;> rw [eq] at qtrue <;> grind
  obtain ⟨r, low, hr, h0, h3, h4⟩ := three_bits _ _ _ hne
  refine ⟨r, low, hr, ?_⟩
  intro t ht
  rcases port_cases t ht with eq|eq|eq <;> subst t <;> assumption

variable {S : Type}

noncomputable def minority {G : PortGraph S} (O : Orientation G) (x : S) : Fin 9 :=
  (minority_data O x).choose

noncomputable def majority {G : PortGraph S} (O : Orientation G) (x : S) : Bool :=
  (minority_data O x).choose_spec.choose

theorem minority_mem {G : PortGraph S} (O : Orientation G) (x : S) :
    minority O x ∈ portSet :=
  (minority_data O x).choose_spec.choose_spec.1

theorem labels {G : PortGraph S} (O : Orientation G) (x : S) {p : Fin 9}
    (hp : p ∈ portSet) :
    indexColor (O.label (x, p)) = (if p = minority O x
      then swapLow (indexColor (majority O x)) else indexColor (majority O x)) := by
  unfold minority majority
  rw [(minority_data O x).choose_spec.choose_spec.2 p hp]
  split
  · exact indexColor_neg _
  · rfl

noncomputable def partner (G : PortGraph S) (a : S × Fin 9) (ha : a.2 ∈ portSet) :
    S × Fin 9 :=
  (G.exists_partner a ((mem_ports a.2).1 ha)).choose

theorem partner_spec (G : PortGraph S) (a : S × Fin 9) (ha : a.2 ∈ portSet) :
    G.crossing a (partner G a ha) :=
  (G.exists_partner a ((mem_ports a.2).1 ha)).choose_spec

noncomputable def edgeAt (G : PortGraph S) (x : S) (p : {p // p ∈ portSet}) :
    Sym2 (S × Fin 9) :=
  s((x, p.val), partner G (x, p.val) p.property)

theorem edgeAt_injective (G : PortGraph S) (x : S) : Function.Injective (edgeAt G x) := by
  intro p q h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Subtype.ext (congrArg Prod.snd h.1)
  · have same := congrArg (fun a : S × Fin 9 => a.1) h.1
    exact (G.other (partner_spec G (x, q.val) q.property) same).elim

variable [DecidableEq S]

noncomputable def eligible {G : PortGraph S} (O : Orientation G) (x : S) :
    Finset (Sym2 (S × Fin 9)) :=
  (portSet.erase (minority O x)).attach.map
    ⟨fun (p : ↥(portSet.erase (minority O x))) => edgeAt G x ⟨p.val, mem_of_mem_erase p.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun q : ↥portSet => q.val) (edgeAt_injective G x h))⟩

omit [DecidableEq S] in
theorem eligible_mem {G : PortGraph S} (O : Orientation G) (x : S)
    (e : Sym2 (S × Fin 9)) :
    e ∈ eligible O x ↔ ∃ p : {p // p ∈ portSet}, p.val ≠ minority O x ∧ edgeAt G x p = e := by
  unfold eligible
  constructor
  · intro he
    obtain ⟨p, _, hp⟩ := mem_map.mp he
    exact ⟨⟨p.val, mem_of_mem_erase p.property⟩, ne_of_mem_erase p.property, hp⟩
  · rintro ⟨p, hn, hp⟩
    exact mem_map.mpr ⟨⟨p.val, mem_erase.mpr ⟨hn, p.property⟩⟩, mem_attach _ _, hp⟩

omit [DecidableEq S] in
theorem eligible_two {G : PortGraph S} (O : Orientation G) (x : S) :
    (eligible O x).card = 2 := by
  simp [eligible, card_erase_of_mem (minority_mem O x), port_card]

theorem eligible_multiplicity {G : PortGraph S} (O : Orientation G)
    (vertices : Finset S) (e : Sym2 (S × Fin 9)) :
    (vertices.filter fun x => e ∈ eligible O x).card ≤ 2 := by
  classical
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hsub : (vertices.filter fun x => s(a, b) ∈ eligible O x) ⊆ {a.1, b.1} := by
      intro x hx
      obtain ⟨p, _, he⟩ := (eligible_mem O x _).mp (mem_filter.mp hx).2
      rcases Sym2.eq_iff.mp he with hn | hn
      · exact mem_insert.mpr (Or.inl (congrArg Prod.fst hn.1))
      · exact mem_insert_of_mem (mem_singleton.mpr (congrArg Prod.fst hn.1))
    calc
      _ ≤ ({a.1, b.1} : Finset S).card := card_le_card hsub
      _ ≤ 2 := card_le_two

variable [Fintype S]

theorem mark_exists {G : PortGraph S} (O : Orientation G) :
    ∃ choice : S → Sym2 (S × Fin 9),
      Function.Injective choice ∧ ∀ x, choice x ∈ eligible O x :=
  PackingMarks.select_distinct_marks (eligible O) (eligible_two O) (eligible_multiplicity O)

noncomputable def choice {G : PortGraph S} (O : Orientation G) :
    S → Sym2 (S × Fin 9) := (mark_exists O).choose

noncomputable def markedPort {G : PortGraph S} (O : Orientation G) (x : S) :
    {p // p ∈ portSet} :=
  ((eligible_mem O x _).mp ((mark_exists O).choose_spec.2 x)).choose

theorem marked_spec {G : PortGraph S} (O : Orientation G) (x : S) :
    (markedPort O x).val ≠ minority O x ∧ edgeAt G x (markedPort O x) = choice O x :=
  ((eligible_mem O x _).mp ((mark_exists O).choose_spec.2 x)).choose_spec

omit [DecidableEq S] [Fintype S] in
theorem edgeAt_cross {G : PortGraph S} {a b : S × Fin 9}
    (h : G.crossing a b) (hp : a.2 ∈ portSet) :
    edgeAt G a.1 ⟨a.2, hp⟩ = s(a, b) := by
  have hpart := G.unique (partner_spec G a hp) h
  exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, hpart⟩)

noncomputable def boundaryData {G : PortGraph S} (O : Orientation G) :
    PetersenExpansion.BoundaryData S where
  crossing := G.crossing
  minority := minority O
  mark := fun x => (markedPort O x).val
  low := fun x => indexColor (majority O x)
  minority_port := fun x => (mem_ports _).1 (minority_mem O x)
  mark_port := fun x => (mem_ports _).1 (markedPort O x).property
  minority_ne_mark := fun x => (marked_spec O x).1.symm
  low_color := fun x => indexColor_low _
  cross_symm := G.symm
  cross_unique := G.unique
  cross_ports := G.endpoints
  cross_colors := by
    intro a b h
    have hp := G.endpoints h
    rw [← labels O a.1 ((mem_ports _).2 hp.1), ← labels O b.1 ((mem_ports _).2 hp.2)]
    exact fun hcolor => O.opposite h (indexColor_inj _ _ hcolor)
  cross_marks := by
    intro a b h ha hb
    have sameEdge : choice O a.1 = choice O b.1 := by
      rw [← (marked_spec O a.1).2, ← (marked_spec O b.1).2]
      have left := edgeAt_cross h (ha ▸ (markedPort O a.1).property)
      have right := edgeAt_cross (G.symm h) (hb ▸ (markedPort O b.1).property)
      have leftPort : (⟨a.2, (mem_ports _).2 (G.endpoints h).1⟩ : {p // p ∈ portSet}) =
          markedPort O a.1 := Subtype.ext ha
      have rightPort : (⟨b.2, (mem_ports _).2 (G.endpoints h).2⟩ : {p // p ∈ portSet}) =
          markedPort O b.1 := Subtype.ext hb
      rw [← leftPort, ← rightPort, left, right]
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
    exact G.other h ((mark_exists O).choose_spec.1 sameEdge)

theorem oriented_port_packing {G : PortGraph S} (O : Orientation G) :
    ∃ color : S × Fin 9 → Fin 4,
      ∀ {a b : S × Fin 9} {length : Nat},
        PackingAssembly.Walk (PetersenExpansion.build (boundaryData O)) length a b →
        color a = color b → length ≤ radius (color a) → a = b :=
  ⟨fun a => PetersenExpansion.localColor (boundaryData O) a.1 a.2,
    fun h equal bound => PetersenExpansion.joined_packing (boundaryData O) h equal bound⟩

#print axioms oriented_port_packing

end PackingPortGraph
