import Conjecture361
import RootedDomination
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Graffiti365

open SimpleGraph Graffiti361 Graffiti376

universe u
variable {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The edges induced by vertices of degree two, represented on the ambient
vertex type. -/
noncomputable def degreeTwoEdges (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∀ v ∈ e, G.degree v = 2

private theorem mem_degreeTwoEdges {v w : V} :
    s(v, w) ∈ degreeTwoEdges G ↔ G.Adj v w ∧ G.degree v = 2 ∧ G.degree w = 2 := by
  classical
  simp [degreeTwoEdges, Sym2.mem_iff, or_imp, forall_and]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem two_cycle_impossible (tree : G.IsTree) {r x y : V}
    (hxr : x ≠ r) (hyr : y ≠ r)
    (hx : treeParent tree r x = y) (hy : treeParent tree r y = x) : False := by
  have h₁ := parent_path_shorter tree hxr
  have h₂ := parent_path_shorter tree hyr
  rw [hx] at h₁
  rw [hy] at h₂
  omega

private noncomputable def orientedSources (tree : G.IsTree) (r : V) : Finset V :=
  Finset.univ.filter fun v => v ≠ r ∧ G.degree v = 2 ∧ G.degree (treeParent tree r v) = 2

private theorem mem_sources (tree : G.IsTree) (r v : V) :
    v ∈ orientedSources tree r ↔
      v ≠ r ∧ G.degree v = 2 ∧ G.degree (treeParent tree r v) = 2 := by
  simp [orientedSources]

private theorem degreeTwo_card (tree : G.IsTree) (r : V) :
    (degreeTwoEdges G).card = (orientedSources tree r).card := by
  classical
  let f (v : V) := s(v, treeParent tree r v)
  have maps : Set.MapsTo f (orientedSources tree r) (degreeTwoEdges G) := by
    intro v hv
    obtain ⟨hne, hv₂, hp₂⟩ := (mem_sources tree r v).mp hv
    exact mem_degreeTwoEdges.mpr ⟨adj_treeParent tree hne, hv₂, hp₂⟩
  have injective : Set.InjOn f (orientedSources tree r) := by
    intro v hv w hw h
    change s(v, treeParent tree r v) = s(w, treeParent tree r w) at h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.1
    · exact (two_cycle_impossible tree ((mem_sources tree r v).mp hv).1
        ((mem_sources tree r w).mp hw).1 h.2 h.1.symm).elim
  have onto : (orientedSources tree r).image f = degreeTwoEdges G := by
    apply Finset.Subset.antisymm
    · intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      exact maps hv
    · intro e he
      revert he
      refine Sym2.inductionOn e ?_
      intro v w he
      obtain ⟨hvw, hv₂, hw₂⟩ := mem_degreeTwoEdges.mp he
      rcases treeParent_edge (root := r) tree hvw with h | h
      · refine Finset.mem_image.mpr ⟨v, (mem_sources tree r v).mpr ⟨?_, hv₂, h ▸ hw₂⟩, ?_⟩
        · intro he
          have hpr := congrArg (treeParent tree r) he
          rw [h, treeParent_root] at hpr
          exact hvw.ne (he.trans hpr.symm)
        · simp [f, h]
      · refine Finset.mem_image.mpr ⟨w, (mem_sources tree r w).mpr ⟨?_, hw₂, h ▸ hv₂⟩, ?_⟩
        · intro he
          have hpr := congrArg (treeParent tree r) he
          rw [h, treeParent_root] at hpr
          exact hvw.ne (hpr.trans he.symm)
        · simp [f, h, Sym2.eq_swap]
  rw [← onto, Finset.card_image_of_injOn injective]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem isolated_independent {u v : V} (hu : IsolatedSupport G.Adj u)
    (hv : IsolatedSupport G.Adj v) (h : G.Adj u v) : False := hu.2 v h hv.1

private theorem isolated_child_leaf (tree : G.IsTree) {r u v : V}
    (hr : G.degree r = 2) (hrI : ¬ IsolatedSupport G.Adj r)
    (hu : IsolatedSupport G.Adj u) (hu₂ : G.degree u = 2)
    (hv : v ≠ r) (hpv : treeParent tree r v = u) : G.degree v = 1 := by
  classical
  let p := treeParent tree r
  have hu' : u ≠ r := fun h => hrI (h ▸ hu)
  have hpu : G.Adj u (p u) := adj_treeParent tree hu'
  have huv : G.Adj u v := (hpv ▸ adj_treeParent tree hv).symm
  have hne : v ≠ p u := fun h => two_cycle_impossible tree hu' hv h.symm hpv
  obtain ⟨l, hla, hluniq⟩ := hu.1
  have hl1 : G.degree l = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨u, hla, hluniq⟩
  have hlr : l ≠ r := fun h => by rw [h, hr] at hl1; omega
  have hlchild : p l = u := hluniq _ (adj_treeParent tree hlr)
  have hnl : l ≠ p u := fun h => two_cycle_impossible tree hu' hlr h.symm hlchild
  have hchildCount : ((G.neighborFinset u).erase (p u)).card = 1 := by
    have hm : p u ∈ G.neighborFinset u := by simpa using hpu
    rw [Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree, hu₂]
  have hmem (a : V) (ham : G.Adj u a) (han : a ≠ p u) : a ∈ (G.neighborFinset u).erase (p u) :=
    Finset.mem_erase.mpr ⟨han, by simpa using ham⟩
  have hvl := Finset.card_le_one_iff.mp (by omega : ((G.neighborFinset u).erase (p u)).card ≤ 1)
    (hmem v huv hne) (hmem l hla.symm hnl)
  rwa [hvl]

private theorem route_count (tree : G.IsTree) {r : V}
    (hr : G.degree r = 2) (hrI : ¬ IsolatedSupport G.Adj r)
    (D : Finset V) (dom : TotallyDominates G D) :
    (orientedSources tree r).card ≤ 3 * (D \ isolatedSupports G).card := by
  classical
  let p := treeParent tree r
  let S := orientedSources tree r
  let I := isolatedSupports G
  let E := D \ I
  have I_spec (u : V) : u ∈ I ↔ IsolatedSupport G.Adj u := by simp [I, isolatedSupports]
  let route (v z : V) : Prop :=
    z = v ∨ z = p v ∨ p z = v ∨ (p (p z) = v ∧ IsolatedSupport G.Adj (p z))
  have witness (v : V) (hv : v ∈ S) : ∃ z ∈ E, route v z := by
    obtain ⟨hvr, hv₂, hparent₂⟩ := (mem_sources tree r v).mp hv
    by_cases hvE : v ∈ E
    · exact ⟨v, hvE, Or.inl rfl⟩
    by_cases hpE : p v ∈ E
    · exact ⟨p v, hpE, Or.inr (Or.inl rfl)⟩
    have hpI : ¬ IsolatedSupport G.Adj (p v) := by
      intro h
      have hleaf := isolated_child_leaf tree hr hrI h hparent₂ hvr rfl
      omega
    have hpD : p v ∉ D := fun h => hpE (Finset.mem_sdiff.mpr ⟨h, fun j => hpI ((I_spec _).mp j)⟩)
    obtain ⟨w, hwD, hvw⟩ := dom v
    have hw : p w = v :=
      (treeParent_edge tree hvw).resolve_left (fun h => hpD (by change treeParent tree r v ∈ D; rw [h]; exact hwD))
    by_cases hwI : IsolatedSupport G.Adj w
    · have hvI : ¬ IsolatedSupport G.Adj v := fun h => isolated_independent h hwI hvw
      have hvD : v ∉ D := fun h => hvE (Finset.mem_sdiff.mpr ⟨h, fun j => hvI ((I_spec _).mp j)⟩)
      obtain ⟨z, hzD, hwz⟩ := dom w
      have hz : p z = w :=
        (treeParent_edge tree hwz).resolve_left (fun h => hvD ((hw.symm.trans h) ▸ hzD))
      have hzI : ¬ IsolatedSupport G.Adj z := fun h => isolated_independent hwI h hwz
      exact ⟨z, Finset.mem_sdiff.mpr ⟨hzD, fun j => hzI ((I_spec _).mp j)⟩,
        Or.inr (Or.inr (Or.inr ⟨by simpa [hz] using hw, hz.symm ▸ hwI⟩))⟩
    · exact ⟨w, Finset.mem_sdiff.mpr ⟨hwD, fun j => hwI ((I_spec _).mp j)⟩,
        Or.inr (Or.inr (Or.inl hw))⟩
  have bounded (z : V) : (S.filter (fun v => route v z)).card ≤ 3 := by
    let incoming := S.filter fun v => p v = z
    by_cases hz : z = r
    · have rootSet : S.filter (fun v => route v z) ⊆ G.neighborFinset r := by
        intro v hv
        obtain ⟨hvS, hvr⟩ := Finset.mem_filter.mp hv
        have hvne := ((mem_sources tree r v).mp hvS).1
        have hp : p z = r := by rw [hz]; exact treeParent_root tree r
        rcases hvr with hr₁ | hr₂ | hr₃ | ⟨hr₄, _⟩
        · exact (hvne (hr₁.symm.trans hz)).elim
        · have ha : G.Adj v r := by
            have ha' : G.Adj v (p v) := adj_treeParent tree hvne
            rw [← hr₂, hz] at ha'
            exact ha'
          simpa using ha.symm
        · exact (hvne (hr₃.symm.trans hp)).elim
        · have h : v = r := by
            have hpr : p r = r := treeParent_root tree r
            rw [hp, hpr] at hr₄
            exact hr₄.symm
          exact (hvne h).elim
      have bound := Finset.card_le_card rootSet
      rw [G.card_neighborFinset_eq_degree, hr] at bound
      omega
    have hIncoming : incoming.card ≤ 1 := by
      by_cases h₂ : G.degree z = 2
      · have hsub : incoming ⊆ Finset.univ.filter (fun v => p v = z) := by
          intro v hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have hn : p z ∈ G.neighborFinset z := by simpa using adj_treeParent tree hz
        have hle := Finset.card_le_card hsub
        rw [child_set tree hz, Finset.card_erase_of_mem hn, G.card_neighborFinset_eq_degree, h₂] at hle
        exact hle
      · have noIncoming : incoming = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro v hv
          obtain ⟨hvS, hp⟩ := Finset.mem_filter.mp hv
          exact h₂ (hp ▸ ((mem_sources tree r v).mp hvS).2.2)
        simp [noIncoming]
    by_cases hzS : z ∈ S
    · let cover := insert z (insert (p z) incoming)
      have hsub : S.filter (fun v => route v z) ⊆ cover := by
        intro v hv
        obtain ⟨hvS, hvr⟩ := Finset.mem_filter.mp hv
        rcases hvr with hr₁ | hr₂ | hr₃ | ⟨_, huI⟩
        · simp [cover, hr₁]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hvS, hr₂.symm⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hr₃.symm))
        · obtain ⟨_, hz₂, hp₂⟩ := (mem_sources tree r z).mp hzS
          have h₁ := isolated_child_leaf tree hr hrI huI hp₂ hz rfl
          omega
      have hcover : cover.card ≤ incoming.card + 2 := by
        exact (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      have hf := Finset.card_le_card hsub
      omega
    · let cover := insert (p z) (insert (p (p z)) incoming)
      have hsub : S.filter (fun v => route v z) ⊆ cover := by
        intro v hv
        obtain ⟨hvS, hvr⟩ := Finset.mem_filter.mp hv
        rcases hvr with hr₁ | hr₂ | hr₃ | ⟨hr₄, _⟩
        · exact (hzS (hr₁.symm ▸ hvS)).elim
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hvS, hr₂.symm⟩))
        · exact Finset.mem_insert.mpr (Or.inl hr₃.symm)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hr₄.symm))
      have hcover : cover.card ≤ incoming.card + 2 := by
        exact (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      have hf := Finset.card_le_card hsub
      omega
  have extWitness : ∀ v : V, ∃ z : V, v ∈ S → z ∈ E ∧ route v z := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨z, hz, hroute⟩ := witness v hv
      exact ⟨z, fun _ => ⟨hz, hroute⟩⟩
    · exact ⟨r, fun h => (hv h).elim⟩
  let f (v : V) := (extWitness v).choose
  have maps : Set.MapsTo f S E := fun v hv => ((extWitness v).choose_spec hv).1
  have hroute (v : V) (hv : v ∈ S) : route v (f v) := ((extWitness v).choose_spec hv).2
  rw [Finset.card_eq_sum_card_fiberwise maps, Nat.mul_comm]
  calc
    _ ≤ ∑ _ ∈ E, 3 := Finset.sum_le_sum fun z _ => by
      apply (Finset.card_le_card (t := S.filter (fun v => route v z)) ?_).trans (bounded z)
      intro v hv
      obtain ⟨hvS, heq⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvS, heq ▸ hroute v hvS⟩
    _ = _ := by simp [E, I]

/-- Every total dominating set in a finite tree satisfies the Conjecture 365 bound. -/
theorem totalDominatingSet_bound_365 (tree : G.IsTree) {D : Finset V}
    (dom : TotallyDominates G D) :
    3 * (isolatedSupports G).card + (degreeTwoEdges G).card ≤ 3 * D.card := by
  classical
  have hI : isolatedSupports G ⊆ D := by
    intro v hv
    have hvI : IsolatedSupport G.Adj v := by simpa [isolatedSupports] using hv
    exact support_in_dom dom hvI.1
  have hle : (isolatedSupports G).card ≤ D.card := Finset.card_le_card hI
  by_cases hE : (degreeTwoEdges G).Nonempty
  · obtain ⟨e, he⟩ := hE
    have hroot : ∃ r : V, G.degree r = 2 ∧ ¬ IsolatedSupport G.Adj r := by
      revert he
      refine Sym2.inductionOn e ?_
      intro u v huv
      obtain ⟨hadj, hu₂, hv₂⟩ := mem_degreeTwoEdges.mp huv
      by_cases huI : IsolatedSupport G.Adj u
      · exact ⟨v, hv₂, fun hvI => isolated_independent huI hvI hadj⟩
      · exact ⟨u, hu₂, huI⟩
    obtain ⟨r, hr₂, hrI⟩ := hroot
    have hcard := degreeTwo_card tree r
    have hroute := route_count tree hr₂ hrI D dom
    have hsdiff := Finset.card_sdiff_of_subset hI
    omega
  · have hzero : (degreeTwoEdges G).card = 0 := by
      simpa [Finset.nonempty_iff_ne_empty] using hE
    omega

/-- Written on the Wall II, Conjecture 365. -/
theorem conjecture365 (tree : G.IsTree) (order : 2 < Fintype.card V) :
    3 * (isolatedSupports G).card + (degreeTwoEdges G).card ≤
      3 * totalDominationNumber tree order := by
  classical
  obtain ⟨D, dom, hD⟩ := totalDominationNumber_spec tree order
  rw [← hD]
  exact totalDominatingSet_bound_365 tree dom

#print axioms totalDominatingSet_bound_365
#print axioms conjecture365

end Graffiti365
