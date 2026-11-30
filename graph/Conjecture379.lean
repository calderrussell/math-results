import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Conjecture361
import RootedDomination
import DegreeDiversity

namespace Graffiti379

open SimpleGraph Finset Graffiti361 Graffiti376
universe u
variable {V : Type u} {G : SimpleGraph V}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private def componentVertices (G : SimpleGraph V) :
    V ≃ (Σ c : G.ConnectedComponent, ↥c) where
  toFun v := ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
  invFun a := a.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c, ⟨v, hv⟩⟩
    change G.connectedComponentMk v = c at hv
    subst c
    rfl

set_option maxHeartbeats 1000000 in
theorem forest_edges_add_components (forest : G.IsAcyclic) :
    G.edgeFinset.card + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  let split := componentVertices G
  have local_card (c : G.ConnectedComponent) :
      c.toSimpleGraph.edgeFinset.card + 1 = Fintype.card ↥c :=
    (forest.isTree_connectedComponent c).card_edgeFinset
  have local_degree (c : G.ConnectedComponent) (v : ↥c) :
      c.toSimpleGraph.degree v = G.degree v.val := by
    let e : c.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val :=
      { toFun := fun w => ⟨w.val.val, w.property⟩
        invFun := fun w => ⟨⟨w.val, (c.mem_supp_congr_adj w.property).mp v.property⟩, w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr e
  have degreeSum :
      (∑ v : V, G.degree v) =
        ∑ c : G.ConnectedComponent, ∑ v : ↥c, c.toSimpleGraph.degree v := by
    rw [← Fintype.sum_sigma (f := fun p : Σ c : G.ConnectedComponent, ↥c => p.1.toSimpleGraph.degree p.2)]
    exact Fintype.sum_equiv split _ _ (by
      intro v
      change G.degree v = (G.connectedComponentMk v).toSimpleGraph.degree ⟨v, rfl⟩
      exact (local_degree (G.connectedComponentMk v) ⟨v, rfl⟩).symm)
  have edgeSum : G.edgeFinset.card =
      ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card := by
    rw [G.sum_degrees_eq_twice_card_edges] at degreeSum
    have eq (c : G.ConnectedComponent) := c.toSimpleGraph.sum_degrees_eq_twice_card_edges
    simp_rw [eq] at degreeSum
    rw [← Finset.mul_sum] at degreeSum
    omega
  have vertexSum : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card ↥c := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr split
  rw [vertexSum, edgeSum]
  simp_rw [← local_card, Finset.sum_add_distrib]
  simp

set_option maxHeartbeats 1000000 in
theorem induced_edge_balance (A : Finset V) :
    (∑ x ∈ A, G.degree x) + (G.induce (↑Aᶜ : Set V)).edgeFinset.card =
      G.edgeFinset.card + (G.induce (↑A : Set V)).edgeFinset.card := by
  classical
  have sum_inc :
      (∑ x ∈ A, G.degree x) =
        ∑ e ∈ G.edgeFinset, (A.filter (fun x => x ∈ e)).card := by
    simp_rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, card_filter]
    rw [Finset.sum_comm]
  rw [sum_inc, ← G.card_filter_edgeFinset_toFinset_subset,
    ← G.card_filter_edgeFinset_toFinset_subset]
  simp only [Finset.card_filter]
  rw [Finset.card_eq_sum_ones G.edgeFinset]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have adj : G.Adj x y := by simpa using he
    have neq := adj.ne
    have hfilter :
        A.filter (fun z => z ∈ s(x, y)) =
          (({x, y} : Finset V).filter fun z => z ∈ A) := by
      ext z
      simp [Sym2.mem_iff, and_comm]
    have hsubset (B : Finset V) : s(x, y).toFinset ⊆ B ↔ x ∈ B ∧ y ∈ B := by
      simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff]
    have hcard : (∑ z ∈ A, if z ∈ s(x, y) then 1 else 0) =
        (A.filter (fun z => z ∈ s(x, y))).card := (Finset.card_filter _ _).symm
    rw [hcard, hfilter]
    simp only [hsubset, Finset.mem_compl]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [Finset.filter_insert, Finset.filter_singleton, hx, hy, neq]


/-- Independent vertices in a total dominating set force distinct selected edges,
in addition to one edge into the set for each outside vertex. -/
theorem degree_sum_of_domination (A D : Finset V) (sub : A ⊆ D)
    (indep : ∀ {x y}, x ∈ A → y ∈ A → ¬ G.Adj x y)
    (dom : ∀ x, ∃ y ∈ D, G.Adj x y) :
    Dᶜ.card + 2 * A.card ≤ ∑ x ∈ D, G.degree x := by
  classical
  choose pick hpickD hpickAdj using dom
  let P := Σ _ : V, V
  let cross (x : V) : P := ⟨pick x, x⟩
  let out (x : V) : P := ⟨x, pick x⟩
  let back (x : V) : P := ⟨pick x, x⟩
  let C := Dᶜ.image cross
  let L := A.image out
  let R := A.image back
  let incidences := D.sigma (fun x => G.neighborFinset x)
  have pickOutsideA {x : V} (hx : x ∈ A) : pick x ∉ A :=
    fun hy => indep hx hy (hpickAdj x)
  have hCL : Disjoint C L := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, heq⟩ := mem_image.mp hq
    have hxy : pick y = x := congrArg (fun t : P => t.2) heq
    exact (mem_compl.mp hx) (hxy ▸ hpickD y)
  have hCR : Disjoint C R := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, heq⟩ := mem_image.mp hq
    have hxy : y = x := congrArg (fun t : P => t.2) heq
    exact (mem_compl.mp hx) (hxy ▸ sub hy)
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, heq⟩ := mem_image.mp hq
    have hxy : pick y = x := congrArg (fun t : P => t.1) heq
    exact pickOutsideA hy (hxy ▸ hx)
  have hsub : C ∪ (L ∪ R) ⊆ incidences := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact mem_sigma.mpr ⟨hpickD x, G.mem_neighborFinset _ _ |>.2 (hpickAdj x).symm⟩
    · rcases mem_union.mp hp with hp | hp
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        exact mem_sigma.mpr ⟨sub hx, G.mem_neighborFinset _ _ |>.2 (hpickAdj x)⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
        exact mem_sigma.mpr ⟨hpickD x, G.mem_neighborFinset _ _ |>.2 (hpickAdj x).symm⟩
  have hcardC : C.card = Dᶜ.card := card_image_of_injective _ fun _ _ h =>
    congrArg (fun t : P => t.2) h
  have hcardL : L.card = A.card := card_image_of_injective _ fun _ _ h =>
    congrArg (fun t : P => t.1) h
  have hcardR : R.card = A.card := card_image_of_injective _ fun _ _ h =>
    congrArg (fun t : P => t.2) h
  have hcardI : incidences.card = ∑ x ∈ D, G.degree x := by
    rw [Finset.card_sigma]
    rfl
  have hbound := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hCL, hCR⟩),
    card_union_of_disjoint hLR, hcardC, hcardL, hcardR, hcardI] at hbound
  omega


theorem excess_sum_of_domination (tree : G.IsTree) (A D : Finset V) (sub : A ⊆ D)
    (indep : ∀ {x y}, x ∈ A → y ∈ A → ¬ G.Adj x y)
    (dom : ∀ x, ∃ y ∈ D, G.Adj x y) :
    (∑ x ∈ Dᶜ, (G.degree x - 1)) + 2 * A.card + 2 ≤ 2 * D.card := by
  classical
  have degree_pos (x : V) : 0 < G.degree x := by
    obtain ⟨y, _, hxy⟩ := dom x
    exact hxy.degree_pos_left
  have excess :
      (∑ x ∈ Dᶜ, (G.degree x - 1)) + Dᶜ.card = ∑ x ∈ Dᶜ, G.degree x := by
    rw [Finset.card_eq_sum_ones Dᶜ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := degree_pos x
    omega
  have partition := Finset.sum_add_sum_compl D (fun x => G.degree x)
  have edges := tree.card_edgeFinset
  rw [G.sum_degrees_eq_twice_card_edges] at partition
  have counts := Finset.card_add_card_compl D
  have lower := degree_sum_of_domination A D sub indep dom
  omega

/-- The set of vertices of maximum degree in `G`. -/
def maxDegreeSet (G : SimpleGraph V) [DecidableRel G.Adj] : Set V :=
  {v : V | G.degree v = G.maxDegree}

/-- The number `c_Δ(G)` of connected components of the subgraph induced by the
vertices of maximum degree. -/
noncomputable def maxDegreeComponents (G : SimpleGraph V) [DecidableRel G.Adj] : Nat := by
  classical
  exact Fintype.card (G.induce (maxDegreeSet G)).ConnectedComponent

/-- The degree diversity `dd(G)`: the number of distinct vertex degrees in `G`. -/
noncomputable def degreeDiversity (G : SimpleGraph V) [DecidableRel G.Adj] : Nat := by
  classical
  exact (Finset.univ.image fun v => G.degree v).card

/-- Choosing one vertex from each connected component of the subgraph induced by
the maximum-degree vertices yields an independent set of size `c_Δ(G)` whose
vertices all have degree `Δ(G)`. -/
theorem exists_maxDegree_component_reps (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A : Finset V,
      A.card = maxDegreeComponents G ∧
      (∀ a ∈ A, G.degree a = G.maxDegree) ∧
      (∀ {a b}, a ∈ A → b ∈ A → ¬ G.Adj a b) := by
  classical
  let H := G.induce (maxDegreeSet G)
  choose rep hrep using fun c : H.ConnectedComponent => c.exists_rep
  let f : H.ConnectedComponent → V := fun c => (rep c).val
  have hf : Function.Injective f := by
    intro c₁ c₂ heq
    have hsub : rep c₁ = rep c₂ := Subtype.ext heq
    rw [← hrep c₁, ← hrep c₂, hsub]
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
    exact Fintype.card_congr (Equiv.refl _)
  · intro a ha
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ha
    exact (rep c).property
  · intro a b ha hb hab
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hb
    have hadj : H.Adj (rep c₁) (rep c₂) := hab
    have hcomp : c₁ = c₂ := by
      rw [← hrep c₁, ← hrep c₂]
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    exact hab.ne (by rw [hcomp])

private theorem maxDegreeComponents_le_one_of_all_max (tree : G.IsTree)
    (hall : ∀ v : V, G.degree v = G.maxDegree) :
    maxDegreeComponents G ≤ 1 := by
  classical
  let H := G.induce (maxDegreeSet G)
  have liftReach : ∀ {u v : V} (hu : u ∈ maxDegreeSet G) (hv : v ∈ maxDegreeSet G),
      G.Reachable u v → H.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    rintro u v hu hv ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      exact (SimpleGraph.Adj.reachable (show H.Adj ⟨a, hu⟩ ⟨b, hall b⟩ from hab)).trans
        (ih (hall b) hv)
  have hsub : Subsingleton H.ConnectedComponent := by
    refine ⟨fun c₁ c₂ => ?_⟩
    obtain ⟨x₁, rfl⟩ := c₁.exists_rep
    obtain ⟨x₂, rfl⟩ := c₂.exists_rep
    exact SimpleGraph.ConnectedComponent.eq.mpr
      (liftReach x₁.property x₂.property (tree.connected x₁.val x₂.val))
  have hcard : Fintype.card H.ConnectedComponent ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr hsub
  have heq : maxDegreeComponents G = Fintype.card H.ConnectedComponent :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- Every total dominating set in a finite tree satisfies
`3 * c_Δ(T) + dd(T) ≤ 3 * |D|`. -/
theorem totalDominatingSet_bound_379 (tree : G.IsTree) {D : Finset V}
    (dom : TotallyDominates G D) :
    3 * maxDegreeComponents G + degreeDiversity G ≤ 3 * D.card := by
  classical
  have hpos : ∀ v : V, 0 < G.degree v := by
    intro v
    obtain ⟨w, _, hvw⟩ := dom v
    exact hvw.degree_pos_left
  have hdiv_le : degreeDiversity G ≤ G.maxDegree := by
    simpa [degreeDiversity] using
      diversity_le_max (fun v => G.degree v) G.maxDegree hpos G.degree_le_maxDegree
  by_cases hdelta : G.maxDegree ≤ 1
  · have hall : ∀ v : V, G.degree v = G.maxDegree := by
      intro v
      have h1 := hpos v
      have h2 := G.degree_le_maxDegree v
      omega
    have hc : maxDegreeComponents G ≤ 1 := maxDegreeComponents_le_one_of_all_max tree hall
    have hD : 2 ≤ D.card := by
      obtain ⟨u⟩ := tree.connected.nonempty
      obtain ⟨v, hv, _⟩ := dom u
      obtain ⟨w, hw, hvw⟩ := dom v
      exact Finset.one_lt_card.mpr ⟨v, hv, w, hw, hvw.ne⟩
    omega
  · have hdelta2 : 2 ≤ G.maxDegree := by omega
    obtain ⟨A, hAcard, hAdeg, hAindep⟩ := exists_maxDegree_component_reps G
    rw [← hAcard]
    by_cases hsub : A ⊆ D
    · have hexcess := excess_sum_of_domination tree A D hsub hAindep dom
      have hdiv : degreeDiversity G ≤ (D \ A).card + (∑ x ∈ Dᶜ, (G.degree x - 1)) + 2 := by
        simpa [degreeDiversity] using
          diversity_le_selected_add_excess (fun v => G.degree v) D A G.maxDegree hpos hAdeg
      have hsdiff := Finset.card_sdiff_of_subset hsub
      have hAleD := Finset.card_le_card hsub
      omega
    · have hmiss : 1 ≤ (A \ D).card :=
        Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hsub)
      have hroom := independent_domination_card tree A D G.maxDegree hAdeg hAindep dom
      have hAparts := Finset.card_sdiff_add_card_inter A D
      have hDparts := Finset.card_sdiff_add_card_inter D A
      rw [Finset.inter_comm D A] at hDparts
      have hcard : A.card + (D \ A).card = D.card + (A \ D).card := by omega
      exact missing_bound hdelta2 hmiss hcard hroom hdiv_le

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem exists_totalDominatingSize_ge_two (tree : G.IsTree)
    (order : 2 ≤ Fintype.card V) :
    ∃ k, ∃ D : Finset V, TotallyDominates G D ∧ D.card = k := by
  classical
  have huniv : 1 < (Finset.univ : Finset V).card := by
    simp only [Finset.card_univ]
    omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp huniv
  let : Nontrivial V := ⟨a, b, hab⟩
  refine ⟨Fintype.card V, Finset.univ, ?_, Finset.card_univ⟩
  intro v
  obtain ⟨w, hw⟩ := tree.connected.preconnected.exists_adj_of_nontrivial v
  exact ⟨w, Finset.mem_univ w, hw⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The minimum cardinality of a total dominating set in a tree on at least two
vertices. -/
noncomputable def minTotalDomination (tree : G.IsTree)
    (order : 2 ≤ Fintype.card V) : Nat := by
  classical
  exact Nat.find (exists_totalDominatingSize_ge_two tree order)

/-- Written on the Wall II, Conjecture 379 (DeLaViña–Larson–Pepper–Waller
Conjecture 1), for every finite tree on at least two vertices. -/
theorem conjecture379 (tree : G.IsTree) (order : 2 ≤ Fintype.card V) :
    3 * maxDegreeComponents G + degreeDiversity G ≤
      3 * minTotalDomination tree order := by
  classical
  obtain ⟨D, dom, hD⟩ := Nat.find_spec (exists_totalDominatingSize_ge_two tree order)
  unfold minTotalDomination
  rw [← hD]
  exact totalDominatingSet_bound_379 tree dom

/-- Conjecture 379 stated with `Graffiti361.totalDominationNumber` for trees of
order greater than two. -/
theorem conjecture379_gt_two (tree : G.IsTree) (order : 2 < Fintype.card V) :
    3 * maxDegreeComponents G + degreeDiversity G ≤
      3 * totalDominationNumber tree order := by
  classical
  obtain ⟨D, dom, hD⟩ := totalDominationNumber_spec tree order
  rw [← hD]
  exact totalDominatingSet_bound_379 tree dom

#print axioms exists_maxDegree_component_reps
#print axioms totalDominatingSet_bound_379
#print axioms conjecture379
#print axioms conjecture379_gt_two

end Graffiti379
