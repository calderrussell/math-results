import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Graffiti376

open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}
variable (parent : V → V) (A D : Finset V)

private def Route (b w : V) : Prop :=
  w = b ∨ parent w = b ∨ (parent (parent w) = b ∧ parent w ∈ A ∧ parent w ∈ D)

/-- The injection underlying the maximum-degree lower bound. Its input
specifies a rooted tree by the parent function and the number of children
of each vertex in the independent set missed by the dominating set. -/
theorem rooted_domination_card [Fintype V] [DecidableEq V] (root : V) (k : Nat)
    (hRoot : parent root = root) (hRootD : root ∈ D) (hRootA : root ∉ A)
    (hParent : ∀ v, v ≠ root → G.Adj v (parent v))
    (hEdge : ∀ {a b}, G.Adj a b → parent a = b ∨ parent b = a)
    (hIndep : ∀ {a b}, a ∈ A → b ∈ A → ¬G.Adj a b)
    (hDom : ∀ v, ∃ w ∈ D, G.Adj v w)
    (hChildren : ∀ a ∈ A \ D, (Finset.univ.filter (fun b => parent b = a)).card = k) :
    k * (A \ D).card + 1 ≤ (D \ A).card := by
  classical
  have hParentOut : ∀ {a}, a ∈ A → parent a ∉ A := by
    intro a ha hpa
    have hne : a ≠ root := by rintro rfl; exact hRootA ha
    exact hIndep ha hpa (hParent a hne)
  have hRoute (a b : V) (ha : a ∈ A \ D) (hb : parent b = a) :
      ∃ w, w ∈ D \ A ∧ w ≠ root ∧ Route parent A D b w := by
    have haA := (Finset.mem_sdiff.mp ha).1
    have haD := (Finset.mem_sdiff.mp ha).2
    have hNotRoot : a ≠ root := by rintro rfl; exact hRootA haA
    have hbRoot : b ≠ root := by
      intro h
      subst b
      exact hNotRoot (hb.symm.trans hRoot)
    obtain ⟨c, hcD, hbc⟩ := hDom b
    have hc : parent c = b := by
      rcases hEdge hbc with hc | hc
      · exact (haD (by rwa [← hb, hc])).elim
      · exact hc
    have hcRoot : c ≠ root := by
      intro h
      subst c
      exact hbRoot (hc.symm.trans hRoot)
    by_cases hcA : c ∈ A
    · by_cases hbD : b ∈ D
      · exact ⟨b, Finset.mem_sdiff.mpr ⟨hbD, fun hbA => hIndep hbA hcA hbc⟩,
          hbRoot, Or.inl rfl⟩
      · obtain ⟨d, hdD, hcd⟩ := hDom c
        have hd : parent d = c := by
          rcases hEdge hcd with hd | hd
          · exact (hbD (by rwa [← hc, hd])).elim
          · exact hd
        have hdRoot : d ≠ root := by
          intro h
          subst d
          exact hcRoot (hd.symm.trans hRoot)
        exact ⟨d, Finset.mem_sdiff.mpr ⟨hdD, fun hdA => hIndep hcA hdA hcd⟩,
          hdRoot, Or.inr (Or.inr ⟨hd ▸ hc, hd.symm ▸ hcA, hd.symm ▸ hcD⟩)⟩
    · exact ⟨c, Finset.mem_sdiff.mpr ⟨hcD, hcA⟩, hcRoot, Or.inr (Or.inl hc)⟩
  have hInjective (a b a' b' w : V) (ha : a ∈ A \ D) (ha' : a' ∈ A \ D)
      (hb : parent b = a) (hb' : parent b' = a')
      (r : Route parent A D b w) (r' : Route parent A D b' w) : b = b' := by
    obtain ⟨haA, haD⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨haA', haD'⟩ := Finset.mem_sdiff.mp ha'
    have hpA := hParentOut haA
    have hpA' := hParentOut haA'
    rcases r with r | r | ⟨r, _, rD⟩ <;>
      rcases r' with r' | r' | ⟨r', _, rD'⟩ <;> grind
  let B (a : V) := Finset.univ.filter (fun b => parent b = a)
  let pairs := (A \ D).sigma B
  let target := (D \ A).erase root
  have witness (p : pairs) : ∃ w ∈ target, Route parent A D p.1.2 w := by
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp p.property
    obtain ⟨w, hw, hn, hr⟩ := hRoute p.1.1 p.1.2 ha (Finset.mem_filter.mp hb).2
    exact ⟨w, Finset.mem_erase.mpr ⟨hn, hw⟩, hr⟩
  let f (p : pairs) : target := ⟨(witness p).choose, (witness p).choose_spec.1⟩
  have injective : Function.Injective f := by
    intro p q he
    have hval : (f p).1 = (f q).1 := congrArg Subtype.val he
    obtain ⟨hpa, hpb⟩ := Finset.mem_sigma.mp p.property
    obtain ⟨hqa, hqb⟩ := Finset.mem_sigma.mp q.property
    have hp := (Finset.mem_filter.mp hpb).2
    have hq := (Finset.mem_filter.mp hqb).2
    have hr : Route parent A D p.1.2 (f p).1 := (witness p).choose_spec.2
    have hr' : Route parent A D q.1.2 (f q).1 := (witness q).choose_spec.2
    rw [← hval] at hr'
    have heq := hInjective p.1.1 p.1.2 q.1.1 q.1.2 (f p).1 hpa hqa hp hq hr hr'
    apply Subtype.ext
    have hea : p.1.1 = q.1.1 := hp.symm.trans (heq ▸ hq)
    cases p with
    | mk p hp' =>
      cases q with
      | mk q hq' =>
        cases p
        cases q
        cases hea
        cases heq
        rfl
  have hcard := Finset.card_le_card_of_injective injective
  have hpairs : pairs.card = k * (A \ D).card := by
    rw [Finset.card_sigma, Finset.sum_const_nat hChildren, Nat.mul_comm]
  have htarget : target.card + 1 = (D \ A).card :=
    Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hRootD, hRootA⟩)
  omega

#print axioms rooted_domination_card

end Graffiti376

namespace Graffiti376

open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}

noncomputable def toRoot (tree : G.IsTree) (root v : V) : G.Path v root :=
  ⟨(tree.existsUnique_path v root).exists.choose,
    (tree.existsUnique_path v root).exists.choose_spec⟩

noncomputable def treeParent (tree : G.IsTree) (root v : V) : V :=
  (toRoot tree root v).1.snd

theorem treeParent_root (tree : G.IsTree) (root : V) :
    treeParent tree root root = root := by
  have heq : toRoot tree root root = ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩ :=
    (tree.isAcyclic.subsingleton_path root root).elim _ _
  simp [treeParent, heq]

theorem adj_treeParent (tree : G.IsTree) {root v : V} (h : v ≠ root) :
    G.Adj v (treeParent tree root v) :=
  (toRoot tree root v).1.adj_snd (SimpleGraph.Walk.not_nil_of_ne h)

theorem treeParent_edge (tree : G.IsTree) {root a b : V}
    (h : G.Adj a b) : treeParent tree root a = b ∨ treeParent tree root b = a := by
  classical
  let p := (toRoot tree root a).1
  have hp : p.IsPath := (toRoot tree root a).2
  by_cases hs : b ∈ p.support
  · exact Or.inl (tree.isAcyclic.eq_snd_of_adj_start hp h hs).symm
  · have heq : toRoot tree root b = ⟨p.cons h.symm, hp.cons hs⟩ :=
      (tree.isAcyclic.subsingleton_path b root).elim _ _
    exact Or.inr (by simp [treeParent, heq])

theorem parent_path_shorter (tree : G.IsTree) {root a : V} (ha : a ≠ root) :
    (toRoot tree root (treeParent tree root a)).1.length < (toRoot tree root a).1.length := by
  let p := (toRoot tree root a).1
  have hp : p.IsPath := (toRoot tree root a).2
  have hn : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne ha
  have htail : p.tail.IsPath := by
    have hcons : (p.tail.cons (p.adj_snd hn)).IsPath := by simpa only [p.cons_tail_eq hn] using hp
    exact hcons.of_cons
  have heq : toRoot tree root (treeParent tree root a) = ⟨p.tail, htail⟩ :=
    (tree.isAcyclic.subsingleton_path p.snd root).elim _ _
  rw [heq]
  exact Nat.lt_of_succ_le (p.length_tail_add_one hn).le

theorem child_set [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (tree : G.IsTree) {root a : V} (ha : a ≠ root) :
    (Finset.univ.filter (fun b => treeParent tree root b = a)) =
      (G.neighborFinset a).erase (treeParent tree root a) := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset]
  constructor
  · intro hb
    have hb' : b ≠ root := by
      intro he
      exact ha (hb.symm.trans (he ▸ treeParent_root tree b))
    refine ⟨?_, (hb ▸ adj_treeParent tree hb').symm⟩
    intro h
    have hs₁ := parent_path_shorter tree ha
    have hs₂ := parent_path_shorter tree hb'
    rw [← h] at hs₁
    rw [hb] at hs₂
    omega
  · rintro ⟨hn, hab⟩
    exact (treeParent_edge tree hab).resolve_left (Ne.symm hn)

/-- A lower bound for any total dominating set and any independent set of
vertices with the same degree. -/
theorem independent_domination_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (tree : G.IsTree) (A D : Finset V)
    (delta : Nat) (hdelta : ∀ a ∈ A, G.degree a = delta)
    (hIndep : ∀ {a b}, a ∈ A → b ∈ A → ¬G.Adj a b)
    (hDom : ∀ v, ∃ w ∈ D, G.Adj v w) :
    (delta - 1) * (A \ D).card + 1 ≤ (D \ A).card := by
  obtain ⟨v⟩ := tree.connected.nonempty
  obtain ⟨x, hx, _⟩ := hDom v
  obtain ⟨y, hy, hxy⟩ := hDom x
  have hRoot : ∃ z, z ∈ D ∧ z ∉ A := by
    by_cases hxa : x ∈ A
    · exact ⟨y, hy, fun hya => hIndep hxa hya hxy⟩
    · exact ⟨x, hx, hxa⟩
  obtain ⟨root, hrD, hrA⟩ := hRoot
  apply rooted_domination_card (treeParent tree root) A D root (delta - 1)
    (treeParent_root tree root) hrD hrA (fun _ => adj_treeParent tree)
    (treeParent_edge tree) hIndep hDom
  intro a ha
  have haA := (Finset.mem_sdiff.mp ha).1
  have haRoot : a ≠ root := by rintro rfl; exact hrA haA
  rw [child_set tree haRoot, Finset.card_erase_of_mem
    (by simpa using adj_treeParent tree haRoot)]
  exact congrArg (· - 1) (hdelta a haA)

#print axioms independent_domination_card

end Graffiti376
