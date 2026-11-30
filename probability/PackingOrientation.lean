import PackingPortGraph
import Mathlib.Data.Fintype.Prod

namespace PackingPortGraph

open Finset PetersenGadget

variable {S : Type} [Fintype S] [DecidableEq S]

private noncomputable def edgeChoices (G : PortGraph S) (x : S)
    (options : Finset ↥portSet) : Finset (Sym2 (S × Fin 9)) :=
  options.map ⟨edgeAt G x, edgeAt_injective G x⟩

omit [Fintype S] in
private theorem choosePorts {X : Type} [Fintype X] (G : PortGraph S)
    (base : X → S) (hbase : Function.Injective base)
    (options : X → Finset ↥portSet) (hsize : ∀ x, (options x).card = 2) :
    ∃ choice : X → ↥portSet, (∀ x, choice x ∈ options x) ∧
      Function.Injective (fun x => edgeAt G (base x) (choice x)) := by
  classical
  let eligible := fun x => edgeChoices G (base x) (options x)
  have hcard : ∀ x, (eligible x).card = 2 := by simp [eligible, edgeChoices, hsize]
  have hmul (xs : Finset X) (e : Sym2 (S × Fin 9)) :
      (xs.filter fun x => e ∈ eligible x).card ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      apply le_trans _ (card_le_two (a := a.1) (b := b.1))
      refine card_le_card_of_injOn base ?_ (fun _ _ _ _ h => hbase h)
      intro x hx
      obtain ⟨p, _, he⟩ := mem_map.mp (mem_filter.mp hx).2
      change edgeAt G (base x) p = s(a,b) at he
      rcases Sym2.eq_iff.mp he with h | h
      · exact mem_insert.mpr (Or.inl (congrArg Prod.fst h.1))
      · exact mem_insert_of_mem (mem_singleton.mpr (congrArg Prod.fst h.1))
  obtain ⟨edge, hinj, hmem⟩ := PackingMarks.select_distinct_marks eligible hcard hmul
  have lift (x : X) : ∃ p ∈ options x, edgeAt G (base x) p = edge x :=
    mem_map.mp (hmem x)
  choose choice hchoice hedge using lift
  exact ⟨choice, hchoice, fun {x y} h => hinj ((hedge x).symm.trans (h.trans (hedge y)))⟩

private noncomputable def oppositePort (G : PortGraph S) (a : S × Fin 9) :
    S × Fin 9 :=
  if h : a.2 ∈ portSet then partner G a h else a

omit [Fintype S] [DecidableEq S] in
private theorem oppositePort_eq {G : PortGraph S} {a b : S × Fin 9}
    (h : G.crossing a b) : oppositePort G a = b := by
  have hp := (mem_ports a.2).2 (G.endpoints h).1
  rw [oppositePort, dif_pos hp]
  exact G.unique (partner_spec G a hp) h

private theorem ordered_label_opposite {A : Type} (rank : A → Nat)
    (forceTail : A → A → Prop) [DecidableRel forceTail] {a b : A} (hrank : rank a ≠ rank b)
    (hforced : ¬ (forceTail a b ∧ forceTail b a)) :
    (if forceTail a b then true else if forceTail b a then false else decide (rank a < rank b)) ≠
      (if forceTail b a then true else if forceTail a b then false else decide (rank b < rank a)) := by
  classical
  by_cases hab : forceTail a b
  · have hba : ¬ forceTail b a := fun hba => hforced ⟨hab, hba⟩
    simp [hab, hba]
  · by_cases hba : forceTail b a
    · simp [hab, hba]
    · rcases Nat.lt_or_gt_of_ne hrank with hlt | hlt
      · simp [hab, hba, hlt, Nat.not_lt_of_gt hlt]
      · simp [hab, hba, hlt, Nat.not_lt_of_gt hlt]

/-- Orient the port matching so that each base vertex has an incoming and an outgoing edge. -/
theorem orientation_exists (G : PortGraph S) : Nonempty (Orientation G) := by
  classical
  let options : Finset ↥portSet := Finset.univ.erase ⟨4, by decide⟩
  have hoptions : options.card = 2 := by simp [options, port_card]
  obtain ⟨out, _, outInjective⟩ :=
    choosePorts G (id : S → S) Function.injective_id (fun _ => options) (fun _ => hoptions)
  -- First assign a distinct outgoing edge to each vertex. Only vertices without
  -- an incoming assigned edge need another assignment.
  let Missing := {x : S // ∀ p : ↥portSet, ∀ y : S,
    edgeAt G y (out y) = edgeAt G x p → y = x}
  let free (x : Missing) : Finset ↥portSet := Finset.univ.erase (out x.val)
  have hfree (x : Missing) : (free x).card = 2 := by simp [free, port_card]
  obtain ⟨incoming, free_mem, inInjective⟩ :=
    choosePorts G (fun x : Missing => x.val) Subtype.val_injective free hfree
  let Out (a : S × Fin 9) := a.2 = (out a.1).val
  let In (a : S × Fin 9) := ∃ x : Missing, x.val = a.1 ∧ (incoming x).val = a.2
  let forceTail (a b : S × Fin 9) := Out a ∨ In b

  have no_both (a : S × Fin 9) : ¬ (Out a ∧ In a) := by
    rintro ⟨hout, x, hx, hin⟩
    have hne : incoming x ≠ out x.val := ne_of_mem_erase (free_mem x)
    exact hne (Subtype.ext (hin.trans (hout.trans (by rw [hx]))))

  have out_edge {a b : S × Fin 9} (h : G.crossing a b) (ha : Out a) :
      edgeAt G a.1 (out a.1) = s(a,b) := by
    have hp := (mem_ports a.2).2 (G.endpoints h).1
    have he : (⟨a.2, hp⟩ : ↥portSet) = out a.1 := Subtype.ext ha
    exact he ▸ edgeAt_cross h hp

  have in_edge {a b : S × Fin 9} (h : G.crossing a b) {x : Missing}
      (hx : x.val = a.1) (hin : (incoming x).val = a.2) :
      edgeAt G x.val (incoming x) = s(a,b) := by
    revert hin
    rw [hx]
    intro hin
    have hp := (mem_ports a.2).2 (G.endpoints h).1
    have he : (⟨a.2, hp⟩ : ↥portSet) = incoming x := Subtype.ext hin.symm
    exact he ▸ edgeAt_cross h hp

  have tail_unique {a b : S × Fin 9} (h : G.crossing a b) :
      ¬ (forceTail a b ∧ forceTail b a) := by
    have hswap : s(b,a) = s(a,b) := Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
    rintro ⟨ha | hb, hb' | ha'⟩
    · exact G.other h (outInjective ((out_edge h ha).trans
        ((out_edge (G.symm h) hb').trans hswap).symm))
    · exact no_both a ⟨ha, ha'⟩
    · exact no_both b ⟨hb', hb⟩
    · obtain ⟨x, hx, hxin⟩ := ha'
      obtain ⟨y, hy, hyin⟩ := hb
      have hxy : x = y := inInjective ((in_edge h hx hxin).trans
        ((in_edge (G.symm h) hy hyin).trans hswap).symm)
      exact G.other h (hx.symm.trans (hxy ▸ hy))

  let rank : S × Fin 9 → Nat := fun a => (Fintype.equivFin (S × Fin 9) a).val
  have rank_injective : Function.Injective rank := fun _ _ h =>
    (Fintype.equivFin (S × Fin 9)).injective (Fin.ext h)
  let label (a : S × Fin 9) : Bool :=
    if forceTail a (oppositePort G a) then true
    else if forceTail (oppositePort G a) a then false
    else decide (rank a < rank (oppositePort G a))

  have hopposite {a b : S × Fin 9} (h : G.crossing a b) : label a ≠ label b := by
    have hne : a ≠ b := fun he => G.other h (congrArg Prod.fst he)
    simpa only [label, oppositePort_eq h, oppositePort_eq (G.symm h)] using
      ordered_label_opposite rank forceTail (fun he => hne (rank_injective he)) (tail_unique h)

  have tail_true {a b : S × Fin 9} (h : G.crossing a b) (hf : forceTail a b) :
      label a = true := by
    simp [label, oppositePort_eq h, hf]

  have head_false {a b : S × Fin 9} (h : G.crossing a b) (hf : forceTail a b) :
      label b = false := by
    cases hb : label b
    · rfl
    · exact (hopposite h ((tail_true h hf).trans hb.symm)).elim

  refine ⟨⟨label, hopposite, fun x => ?_⟩⟩
  let a : S × Fin 9 := (x, (out x).val)
  have ha : ports.contains a.2 = true := (mem_ports _).1 (out x).property
  obtain ⟨b, hab⟩ := G.exists_partner a ha
  have hatrue : label a = true := tail_true hab (Or.inl rfl)
  have has_incoming : ∃ p : ↥portSet, label (x, p.val) = false := by
    by_cases hx : ∀ p : ↥portSet, ∀ y : S,
        edgeAt G y (out y) = edgeAt G x p → y = x
    · let xm : Missing := ⟨x, hx⟩
      let c : S × Fin 9 := (x, (incoming xm).val)
      obtain ⟨d, hcd⟩ := G.exists_partner c ((mem_ports _).1 (incoming xm).property)
      exact ⟨incoming xm, head_false (G.symm hcd) (Or.inr ⟨xm, rfl, rfl⟩)⟩
    · push Not at hx
      obtain ⟨p, y, hmatch, hy⟩ := hx
      let c : S × Fin 9 := (x, p.val)
      obtain ⟨d, hcd⟩ := G.exists_partner c ((mem_ports _).1 p.property)
      have he : edgeAt G y (out y) = s(c,d) := hmatch.trans (edgeAt_cross hcd p.property)
      rcases Sym2.eq_iff.mp he with he | he
      · exact (hy (congrArg Prod.fst he.1)).elim
      · have eqd : (y, (out y).val) = d := he.1
        have hdout : Out d := by
          rw [← eqd]
        exact ⟨p, head_false (G.symm hcd) (Or.inl hdout)⟩
  obtain ⟨p, hp⟩ := has_incoming
  exact ⟨p.val, (out x).val, (mem_ports _).1 p.property, ha, hp, hatrue⟩

#print axioms orientation_exists

end PackingPortGraph
