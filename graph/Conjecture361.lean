import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Find
import Conjecture361Core
import TreeCenter

namespace Graffiti361

open SimpleGraph
universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A simple path in a tree has the shortest possible length. -/
theorem length_eq_dist (tree : G.IsTree) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hqLength⟩ := tree.connected.exists_path_of_dist u v
  have h := tree.isAcyclic.subsingleton_path u v |>.elim
    (⟨p, hp⟩ : G.Path u v) (⟨q, hq⟩ : G.Path u v)
  have heq : p = q := congrArg Subtype.val h
  exact heq ▸ hqLength

theorem treeMetric (tree : G.IsTree) : TreeMetric G.Adj G.dist where
  adjSymm := fun h => h.symm
  adjIrrefl := fun _ => G.loopless.irrefl _
  self := fun _ => G.dist_self
  triangle := fun _ _ _ => tree.connected.dist_triangle
  one := fun h => dist_eq_one_iff_adj.mpr h
  two := by
    intro u v w uv vw uw
    let p : G.Walk u w := .cons uv (.cons vw .nil)
    have hp : p.IsPath := by simp [p, uv.ne, vw.ne, uw]
    simpa [p] using (length_eq_dist tree hp).symm
  three := by
    intro u v w z uv vw wz uw uz vz
    let p : G.Walk u z := .cons uv (.cons vw (.cons wz .nil))
    have hp : p.IsPath := by simp [p, uv.ne, vw.ne, wz.ne, uw, uz, vz]
    simpa [p] using (length_eq_dist tree hp).symm
  four := by
    intro u v w z y uv vw wz zy uw uz uy vz vy wy
    let p : G.Walk u y := .cons uv (.cons vw (.cons wz (.cons zy .nil)))
    have hp : p.IsPath := by simp [p, uv.ne, vw.ne, wz.ne, zy.ne, uw, uz, uy, vz, vy, wy]
    simpa [p] using (length_eq_dist tree hp).symm

noncomputable def centers [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (Center G.dist)

noncomputable def isolatedSupports [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (IsolatedSupport G.Adj)

def TotallyDominates (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- Conjecture 361 for trees, with the standard two-center theorem supplied separately. -/
theorem bound_of_center_bound [Fintype V] (tree : G.IsTree)
    (order : 2 < Fintype.card V) (center_bound : (centers G).card ≤ 2)
    {D : Finset V} (dom : TotallyDominates G D) :
    (isolatedSupports G).card + (centers G).card ≤ D.card := by
  classical
  let I := isolatedSupports G
  have order' : ∀ x y : V, ∃ v, v ≠ x ∧ v ≠ y := by
    intro x y
    have small : ({x, y} : Finset V).card ≤ 2 := Finset.card_insert_le _ _ |>.trans (by simp)
    have large : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
      simp only [Finset.card_univ]
      omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card large
    simpa using ⟨v, by simpa using hv⟩
  have hI : ∀ v, v ∈ I ↔ IsolatedSupport G.Adj v := by
    simp [I, isolatedSupports]
  have subset : I ⊆ D := fun v hv => support_in_dom dom ((hI v).mp hv).1
  change I.card + (centers G).card ≤ D.card
  by_cases h : I.Nonempty
  · obtain ⟨s, smem⟩ := h
    have hs := (hI s).mp smem
    obtain ⟨x, hx, hsx⟩ := dom s
    have hxI : x ∉ I := fun hmem => hs.2 x hsx ((hI x).mp hmem).1
    have plus_one : I.card + 1 ≤ D.card :=
      by simpa [Finset.card_insert_of_notMem hxI] using Finset.card_le_card (Finset.insert_subset hx subset)
    by_cases enough : I.card + 2 ≤ D.card
    · omega
    have card_one : (D \ I).card = 1 := by
      rw [Finset.card_sdiff_of_subset subset]
      omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp card_one
    have hxy : x = y := by
      have hmem : x ∈ D \ I := Finset.mem_sdiff.mpr ⟨hx, hxI⟩
      simpa [hy] using hmem
    have dom' : ∀ v, ∃ w, (w = x ∨ IsolatedSupport G.Adj w) ∧ G.Adj v w := by
      intro v
      obtain ⟨w, hw, hadj⟩ := dom v
      refine ⟨w, ?_, hadj⟩
      by_cases hwI : w ∈ I
      · exact Or.inr ((hI w).mp hwI)
      · have hmem : w ∈ D \ I := Finset.mem_sdiff.mpr ⟨hw, hwI⟩
        exact Or.inl (by simpa [hy, hxy] using hmem)
    obtain ⟨c, hc⟩ := tight_unique_center (treeMetric tree) order' x s hs
      (fun hi => hxI ((hI x).mpr hi)) dom'
    have center_one : (centers G).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro a b ha hb
      have hca : Center G.dist a := by simpa [centers] using ha
      have hcb : Center G.dist b := by simpa [centers] using hb
      exact (hc a hca).trans (hc b hcb).symm
    omega
  · have hzero : I.card = 0 := by simpa [Finset.nonempty_iff_ne_empty] using h
    obtain ⟨u, _⟩ := order' (Classical.choice tree.connected.nonempty) (Classical.choice tree.connected.nonempty)
    obtain ⟨v, hv, _⟩ := dom u
    obtain ⟨w, hw, hvw⟩ := dom v
    have enough : 2 ≤ D.card := Finset.one_lt_card.mpr ⟨v, hv, w, hw, hvw.ne⟩
    omega

theorem center_iff_mem_center [Finite V] (conn : G.Connected) (c : V) :
    Center G.dist c ↔ c ∈ G.center := by
  rw [G.mem_center_iff]
  constructor
  · intro hc
    apply le_antisymm _ G.radius_le_eccent
    apply le_iInf
    intro u
    obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite u
    rw [← hw, ← (conn u w).coe_dist_eq_edist]
    apply (G.eccent_le_iff c _).mpr
    intro v
    rw [← (conn c v).coe_dist_eq_edist]
    have hu (z : V) : G.dist u z ≤ G.dist u w := by
      have h : G.edist u z ≤ G.edist u w := hw ▸ G.edist_le_eccent
      rw [← (conn u z).coe_dist_eq_edist, ← (conn u w).coe_dist_eq_edist] at h
      exact_mod_cast h
    exact_mod_cast hc u _ hu v
  · intro hc u r hu v
    have hu' : G.eccent u ≤ (r : ℕ∞) := (G.eccent_le_iff u _).mpr fun w => by
      rw [← (conn u w).coe_dist_eq_edist]
      exact_mod_cast hu w
    have h : G.edist c v ≤ (r : ℕ∞) :=
      (G.edist_le_eccent.trans (hc ▸ G.radius_le_eccent)).trans hu'
    rw [← (conn c v).coe_dist_eq_edist] at h
    exact_mod_cast h

/-- Every total dominating set in the trees of the conjecture meets the claimed bound. -/
theorem totalDominatingSet_bound [Fintype V] (tree : G.IsTree)
    (order : 2 < Fintype.card V) {D : Finset V} (dom : TotallyDominates G D) :
    (isolatedSupports G).card + (centers G).card ≤ D.card := by
  classical
  apply bound_of_center_bound tree order _ dom
  have h : centers G = Finset.univ.filter (· ∈ G.center) := by
    ext v
    simp [centers, center_iff_mem_center tree.connected]
  rw [h]
  exact treeCenter_card_le_two tree

private theorem exists_totalDominatingSize [Fintype V] (tree : G.IsTree)
    (order : 2 < Fintype.card V) :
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

/-- The minimum cardinality of a total dominating set. -/
noncomputable def totalDominationNumber [Fintype V] (tree : G.IsTree)
    (order : 2 < Fintype.card V) : Nat := by
  classical
  exact Nat.find (exists_totalDominatingSize tree order)

theorem totalDominationNumber_spec [Fintype V] (tree : G.IsTree)
    (order : 2 < Fintype.card V) :
    ∃ D : Finset V, TotallyDominates G D ∧ D.card = totalDominationNumber tree order := by
  classical
  exact Nat.find_spec (exists_totalDominatingSize tree order)

/-- Written on the Wall II, Conjecture 361. -/
theorem conjecture361 [Fintype V] (tree : G.IsTree) (order : 2 < Fintype.card V) :
    (isolatedSupports G).card + (centers G).card ≤ totalDominationNumber tree order := by
  classical
  obtain ⟨D, dom, hD⟩ := Nat.find_spec (exists_totalDominatingSize tree order)
  unfold totalDominationNumber
  rw [← hD]
  exact totalDominatingSet_bound tree order dom

#print axioms conjecture361

end Graffiti361
