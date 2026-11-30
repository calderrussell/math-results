import Std

namespace Graffiti361

universe u

variable {V : Type u} (A : V → V → Prop) (d : V → V → Nat)

/-- A leaf adjacent to the given support vertex. -/
def LeafAt (l v : V) : Prop := A l v ∧ ∀ w, A l w → w = v

def Support (v : V) : Prop := ∃ l, LeafAt A l v

def IsolatedSupport (v : V) : Prop :=
  Support A v ∧ ∀ w, A v w → ¬ Support A w

/-- Comparing all integral upper bounds on eccentricity gives the usual center predicate. -/
def Center (c : V) : Prop :=
  ∀ u r, (∀ v, d u v ≤ r) → ∀ v, d c v ≤ r

/-- Properties of shortest-path distance in a tree used by the tight case. -/
structure TreeMetric : Prop where
  adjSymm : ∀ {u v}, A u v → A v u
  adjIrrefl : ∀ u, ¬ A u u
  self : ∀ u, d u u = 0
  triangle : ∀ u v w, d u w ≤ d u v + d v w
  one : ∀ {u v}, A u v → d u v = 1
  two : ∀ {u v w}, A u v → A v w → u ≠ w → d u w = 2
  three : ∀ {u v w z}, A u v → A v w → A w z →
    u ≠ w → u ≠ z → v ≠ z → d u z = 3
  four : ∀ {u v w z y}, A u v → A v w → A w z → A z y →
    u ≠ w → u ≠ z → u ≠ y → v ≠ z → v ≠ y → w ≠ y → d u y = 4

variable {A d}

theorem support_in_dom {D : V → Prop}
    (dom : ∀ v, ∃ w, D w ∧ A v w) {s : V} (hs : Support A s) : D s := by
  obtain ⟨l, _, uniqueNeighbor⟩ := hs
  obtain ⟨w, hw, hlw⟩ := dom l
  rwa [uniqueNeighbor w hlw] at hw

/-- A vertex outside a total dominating set that induces a star is a leaf in a tree. -/
theorem leaf_of_outside_star (tree : TreeMetric A d) {I : V → Prop} (x : V)
    (attaches : ∀ i, I i → A i x)
    (dom : ∀ v, ∃ w, (w = x ∨ I w) ∧ A v w) :
    ∀ {l a}, ¬(l = x ∨ I l) → (a = x ∨ I a) → A l a → LeafAt A l a := by
  classical
  let D : V → Prop := fun w => w = x ∨ I w
  have distinct_attachments : ∀ {l a b}, ¬D l → D a → D b →
      A l a → A l b → a = b := by
    intro l a b hl ha hb hla hlb
    by_cases hne : a = b
    · exact hne
    exfalso
    have hlx : l ≠ x := fun h => hl (Or.inl h)
    have hla_ne : l ≠ a := fun h => hl (h.symm ▸ ha)
    have hlb_ne : l ≠ b := fun h => hl (h.symm ▸ hb)
    rcases ha with rfl | ia <;> rcases hb with rfl | ib
    · contradiction
    · have h2 := tree.two hla (tree.adjSymm (attaches b ib)) hlb_ne
      have h1 := tree.one hlb
      omega
    · have h2 := tree.two hlb (tree.adjSymm (attaches a ia)) hla_ne
      have h1 := tree.one hla
      omega
    · have h3 := tree.three hla (attaches a ia) (tree.adjSymm (attaches b ib)) hlx hlb_ne hne
      have h1 := tree.one hlb
      omega
  have no_outside_edge : ∀ {l m}, ¬D l → ¬D m → ¬ A l m := by
    intro l m hl hm hlm
    obtain ⟨a, ha, hla⟩ := dom l
    obtain ⟨b, hb, hmb⟩ := dom m
    have hlx : l ≠ x := fun h => hl (Or.inl h)
    have hmx : m ≠ x := fun h => hm (Or.inl h)
    have hlm_ne : l ≠ m := fun h => tree.adjIrrefl m (h ▸ hlm)
    have hlb : l ≠ b := fun h => hl (h.symm ▸ hb)
    have hma : m ≠ a := fun h => hm (h.symm ▸ ha)
    by_cases hab : a = b
    · subst b
      have h2 := tree.two hla (tree.adjSymm hmb) hlm_ne
      have h1 := tree.one hlm
      omega
    rcases ha with rfl | ia <;> rcases hb with rfl | ib
    · contradiction
    · have h3 := tree.three hla (tree.adjSymm (attaches b ib)) (tree.adjSymm hmb) hlb hlm_ne hmx.symm
      have h1 := tree.one hlm
      omega
    · have h3 := tree.three hla (attaches a ia) (tree.adjSymm hmb) hlx hlm_ne hma.symm
      have h1 := tree.one hlm
      omega
    · have h4 := tree.four hla (attaches a ia) (tree.adjSymm (attaches b ib))
          (tree.adjSymm hmb) hlx hlb hlm_ne hab hma.symm hmx.symm
      have h1 := tree.one hlm
      omega
  intro l a hl ha hla
  refine ⟨hla, fun w hlw => ?_⟩
  by_cases hw : D w
  · exact distinct_attachments hl hw ha hlw hla
  · exact (no_outside_edge hl hw hlw).elim

/-- If a total dominating set consists only of the isolated supports and one extra
vertex, then there is at most one center. -/
theorem tight_unique_center (tree : TreeMetric A d)
    (order : ∀ x y : V, ∃ v, v ≠ x ∧ v ≠ y)
    (x s : V) (hs : IsolatedSupport A s)
    (hx : ¬ IsolatedSupport A x)
    (dom : ∀ v, ∃ w, (w = x ∨ IsolatedSupport A w) ∧ A v w) :
    ∃ c, ∀ v, Center d v → v = c := by
  classical
  let D : V → Prop := fun w => w = x ∨ IsolatedSupport A w
  have attaches : ∀ i, IsolatedSupport A i → A i x := by
    intro i hi
    obtain ⟨w, hw, hiw⟩ := dom i
    rcases hw with rfl | h
    · exact hiw
    · exact (hi.2 w hiw h.1).elim
  have x_not_support : ¬Support A x := hs.2 x (attaches s hs)
  have leaf_branch : ∀ {l}, ¬D l → ∃ a, IsolatedSupport A a ∧ LeafAt A l a := by
    intro l hl
    obtain ⟨a, ha, hla⟩ := dom l
    have leaf := leaf_of_outside_star tree x attaches dom hl ha hla
    rcases ha with rfl | hi
    · exact (x_not_support ⟨l, leaf⟩).elim
    · exact ⟨a, hi, leaf⟩
  by_cases only_s : ∀ i, IsolatedSupport A i → i = s
  · have star : ∀ v, v = s ∨ A v s := by
      intro v
      by_cases hv : D v
      · rcases hv with rfl | hi
        · exact Or.inr (tree.adjSymm (attaches s hs))
        · exact Or.inl (only_s v hi)
      · obtain ⟨a, ha, hla, _⟩ := leaf_branch hv
        exact Or.inr (only_s a ha ▸ hla)
    have radius_s : ∀ v, d s v ≤ 1 := by
      intro v
      rcases star v with rfl | h
      · simp [tree.self]
      · simp [tree.one (tree.adjSymm h)]
    refine ⟨s, fun v hcenter => ?_⟩
    by_cases hv : v = s
    · exact hv
    exfalso
    obtain ⟨w, hws, hwv⟩ := order s v
    have hvs := (star v).resolve_left hv
    have hws' := (star w).resolve_left hws
    have dist := tree.two hvs (tree.adjSymm hws') hwv.symm
    have bound := hcenter s 1 radius_s w
    omega
  · obtain ⟨t, ht⟩ := Classical.not_forall.mp only_s
    have hts : t ≠ s := fun h => ht (fun _ => h)
    have ht : IsolatedSupport A t := Classical.byContradiction (fun hn => ht (fun h => (hn h).elim))
    have x_not_leaf : ∀ i, ¬LeafAt A x i := by
      intro i hli
      exact hts ((hli.2 t (tree.adjSymm (attaches t ht))).trans
        (hli.2 s (tree.adjSymm (attaches s hs))).symm)
    have each_branch_leaf : ∀ i, IsolatedSupport A i → ∃ l, ¬D l ∧ LeafAt A l i := by
      intro i hi
      obtain ⟨l, hli⟩ := hi.1
      refine ⟨l, ?_, hli⟩
      intro hl
      rcases hl with rfl | hl
      · exact x_not_leaf i hli
      · exact hi.2 l (tree.adjSymm hli.1) hl.1
    have other_branch : ∀ a, ∃ b, IsolatedSupport A b ∧ b ≠ a := by
      intro a
      by_cases h : a = s
      · exact ⟨t, ht, h ▸ hts⟩
      · exact ⟨s, hs, Ne.symm h⟩
    have radius_x : ∀ v, d x v ≤ 2 := by
      intro v
      by_cases hv : D v
      · rcases hv with rfl | hi
        · simp [tree.self]
        · simp [tree.one (tree.adjSymm (attaches v hi))]
      · obtain ⟨a, ha, hla⟩ := leaf_branch hv
        have bound := tree.triangle x a v
        rw [tree.one (tree.adjSymm (attaches a ha)), tree.one (tree.adjSymm hla.1)] at bound
        exact bound
    refine ⟨x, fun v hcenter => ?_⟩
    by_cases hvx : v = x
    · exact hvx
    exfalso
    by_cases hv : D v
    · have hi := hv.resolve_left hvx
      obtain ⟨b, hb, hbn⟩ := other_branch v
      obtain ⟨w, hw, hwb⟩ := each_branch_leaf b hb
      have hvw : v ≠ w := fun h => hw (h ▸ hv)
      have hxw : x ≠ w := fun h => hw (Or.inl h.symm)
      have distance := tree.three (attaches v hi) (tree.adjSymm (attaches b hb))
        (tree.adjSymm hwb.1) hbn.symm hvw hxw
      have bound := hcenter x 2 radius_x w
      omega
    · obtain ⟨a, ha, hla⟩ := leaf_branch hv
      obtain ⟨b, hb, hbn⟩ := other_branch a
      obtain ⟨w, hw, hwb⟩ := each_branch_leaf b hb
      have hvb : v ≠ b := fun h => hv (Or.inr (h.symm ▸ hb))
      have hxw : x ≠ w := fun h => hw (Or.inl h.symm)
      have haw : a ≠ w := fun h => hw (Or.inr (h ▸ ha))
      have hvw : v ≠ w := by
        intro h
        subst w
        exact hbn ((hwb.2 a hla.1).symm)
      have distance := tree.four hla.1 (attaches a ha) (tree.adjSymm (attaches b hb))
        (tree.adjSymm hwb.1) hvx hvb hvw hbn.symm haw hxw
      have bound := hcenter x 2 radius_x w
      omega

end Graffiti361
