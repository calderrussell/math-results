import Conjecture361
import RootedDomination
import TreeCentroid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Graffiti376

open SimpleGraph Graffiti361

universe u
variable {V : Type u} {G : SimpleGraph V}
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The maximum-degree vertices with no maximum-degree neighbor. -/
noncomputable def isolatedMaximum (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    G.degree v = G.maxDegree ∧ ∀ w, G.Adj v w → G.degree w < G.maxDegree

omit [DecidableEq V] in
private theorem mem_isolatedMaximum (v : V) :
    v ∈ isolatedMaximum G ↔
      G.degree v = G.maxDegree ∧ ∀ w, G.Adj v w → G.degree w < G.maxDegree := by
  classical
  simp [isolatedMaximum]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem number_dom_enough (tree : G.IsTree) (D : Finset V) (dom : TotallyDominates G D) :
    2 ≤ D.card := by
  obtain ⟨u⟩ := tree.connected.nonempty
  obtain ⟨v, hv, _⟩ := dom u
  obtain ⟨w, hw, ha⟩ := dom v
  exact Finset.one_lt_card.mpr ⟨v, hv, w, hw, ha.ne⟩

/-- A total dominating set within one vertex of the isolated-maximum set
must be the star induced by that set and one further vertex. -/
theorem tight_domination_structure (tree : G.IsTree) (D : Finset V)
    (dom : TotallyDominates G D)
    (hA : (isolatedMaximum G).Nonempty)
    (htight : D.card < (isolatedMaximum G).card + 2) :
    ∃ x, x ∉ isolatedMaximum G ∧ D = insert x (isolatedMaximum G) ∧
      (∀ a ∈ isolatedMaximum G, G.Adj a x) ∧
      (∀ w ∉ D, ∃ a ∈ D, LeafAt G.Adj w a) := by
  classical
  let A := isolatedMaximum G
  have indep : ∀ {a b}, a ∈ A → b ∈ A → ¬G.Adj a b := by
    intro a b ha hb hab
    exact (Nat.ne_of_lt (((mem_isolatedMaximum a).mp ha).2 b hab))
      ((mem_isolatedMaximum b).mp hb).1
  have hcount := independent_domination_card tree A D G.maxDegree
    (fun a ha => ((mem_isolatedMaximum a).mp ha).1) (fun ha hb => indep ha hb) dom
  have hAparts := Finset.card_sdiff_add_card_inter A D
  have hDparts := Finset.card_sdiff_add_card_inter D A
  rw [Finset.inter_comm D A] at hDparts
  change D.card < A.card + 2 at htight
  have hsubset : A ⊆ D := by
    by_cases hdelta : G.maxDegree ≤ 2
    · intro a ha
      obtain ⟨w, _, hw⟩ := dom a
      have hwl := ((mem_isolatedMaximum a).mp ha).2 w hw
      have hwp := hw.degree_pos_right
      have hwone : G.degree w = 1 := by omega
      obtain ⟨y, _, hy⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hwone
      have hwa : LeafAt G.Adj w a := ⟨hw.symm, fun z hz => (hy z hz).trans (hy a hw.symm).symm⟩
      exact support_in_dom dom ⟨w, hwa⟩
    · have hmul : 2 * (A \ D).card ≤ (G.maxDegree - 1) * (A \ D).card :=
        Nat.mul_le_mul_right _ (by omega)
      have hZero : (A \ D).card = 0 := by omega
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hZero)
  obtain ⟨s, hs⟩ := hA
  obtain ⟨x, hx, hsx⟩ := dom s
  have hxA : x ∉ A := fun h => indep hs h hsx
  have hone : (D \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsubset]
    have hcard := Finset.card_le_card (Finset.insert_subset hx hsubset)
    rw [Finset.card_insert_of_notMem hxA] at hcard
    omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hone
  have hxy : x = y := by
    have hm := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
    simpa [hy] using hm
  subst y
  have hEq : D = insert x A := by
    ext v
    constructor
    · intro hv
      by_cases hvA : v ∈ A
      · exact Finset.mem_insert_of_mem hvA
      · have hm : v ∈ D \ A := Finset.mem_sdiff.mpr ⟨hv, hvA⟩
        have he : v = x := by simpa [hy] using hm
        simp [he]
    · intro hv
      exact Finset.insert_subset hx hsubset hv
  have hstar : ∀ a ∈ A, G.Adj a x := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := dom a
    rw [hEq, Finset.mem_insert] at hb
    rcases hb with rfl | hb
    · exact hab
    · exact (indep ha hb hab).elim
  refine ⟨x, hxA, hEq, hstar, ?_⟩
  intro w hw
  obtain ⟨a, ha, hwa⟩ := dom w
  refine ⟨a, ha, leaf_of_outside_star (treeMetric tree) x hstar ?_ ?_ ?_ hwa⟩
  · intro v
    obtain ⟨b, hb, hvb⟩ := dom v
    exact ⟨b, by simpa only [hEq, Finset.mem_insert] using hb, hvb⟩
  · simpa only [hEq, Finset.mem_insert] using hw
  · simpa only [hEq, Finset.mem_insert] using ha

private def starBranch (c v : V) : Finset V :=
  insert v ((G.neighborFinset v).erase c)

private theorem mem_starBranch (c v w : V) :
    w ∈ starBranch (G := G) c v ↔ w = v ∨ w ≠ c ∧ G.Adj v w := by
  simp [starBranch]

private theorem card_starBranch {c v : V} (h : G.Adj c v) :
    (starBranch (G := G) c v).card = G.degree v := by
  unfold starBranch
  have hv : v ∉ (G.neighborFinset v).erase c := by simp
  have hc : c ∈ G.neighborFinset v := by simpa using h.symm
  rw [Finset.card_insert_of_notMem hv, Finset.card_erase_of_mem hc, G.card_neighborFinset_eq_degree]
  have hpos := h.degree_pos_right
  omega

/-- When every neighbor beyond an edge is a leaf, the side beyond the edge
contains only the farther endpoint and its pendant neighbors. -/
private theorem closer_mem_starBranch (tree : G.IsTree) {c v w : V} (_hcv : G.Adj c v)
    (hLeaf : ∀ t, G.Adj v t → t ≠ c → LeafAt G.Adj t v)
    (h : G.dist v w < G.dist c w) : w ∈ starBranch (G := G) c v := by
  apply (mem_starBranch c v w).mpr
  by_cases hvw : v = w
  · exact Or.inl hvw.symm
  let t := treeParent tree w v
  have hvt : G.Adj v t := adj_treeParent tree hvw
  have hv := parent_path_shorter tree hvw
  rw [length_eq_dist tree (toRoot tree w t).2, length_eq_dist tree (toRoot tree w v).2] at hv
  have htc : t ≠ c := by
    intro he
    rw [he] at hv
    omega
  have htw : t = w := by
    by_contra he
    have ht := parent_path_shorter tree he
    have htv : treeParent tree w t = v :=
      (hLeaf t hvt htc).2 _ (adj_treeParent tree he)
    rw [length_eq_dist tree (toRoot tree w (treeParent tree w t)).2,
      length_eq_dist tree (toRoot tree w t).2, htv] at ht
    omega
  exact Or.inr ⟨htw ▸ htc, htw ▸ hvt⟩

private theorem closer_of_leaf (tree : G.IsTree) {c v w : V}
    (hLeaf : LeafAt G.Adj v c) (h : G.dist v w < G.dist c w) : w = v := by
  have hmem := closer_mem_starBranch tree hLeaf.1.symm
    (fun t hvt htc => (htc (hLeaf.2 t hvt)).elim) h
  rcases (mem_starBranch c v w).mp hmem with hw | ⟨hn, ha⟩
  · exact hw
  · exact (hn (hLeaf.2 w ha)).elim

noncomputable def degreeAtMost (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.degree v ≤ k)

omit [DecidableEq V] in
/-- Branch-size and leaf-count certificates in the tight domination case. -/
theorem tight_branch_bound (tree : G.IsTree) (D : Finset V)
    (dom : TotallyDominates G D) (order : 2 < Fintype.card V)
    (hA : (isolatedMaximum G).Nonempty)
    (htight : D.card < (isolatedMaximum G).card + 2) :
    (∃ c, ∀ v, G.Adj c v →
      2 * (Finset.univ.filter (fun w => G.dist v w < G.dist c w)).card < Fintype.card V) ∧
      Fintype.card V / 2 + 1 ≤ (degreeAtMost G 1).card := by
  classical
  let A := isolatedMaximum G
  obtain ⟨x, hxA, hD, hstar, hleaf⟩ := tight_domination_structure tree D dom hA htight
  obtain ⟨a, ha⟩ := hA
  have hdeg (b : V) (hb : b ∈ A) : G.degree b = G.maxDegree :=
    ((mem_isolatedMaximum b).mp hb).1
  have hxdeg : G.degree x < G.maxDegree :=
    ((mem_isolatedMaximum a).mp ha).2 x (hstar a ha)
  have outsideLeaf {w v : V} (hw : w ∉ D) (ha : G.Adj v w) : LeafAt G.Adj w v := by
    obtain ⟨b, _, hl⟩ := hleaf w hw
    have hbv := hl.2 v ha.symm
    exact hbv ▸ hl
  have markLeaf (b : V) (hb : b ∈ A) (w : V) (hbw : G.Adj b w) (hwn : w ≠ x) :
      LeafAt G.Adj w b := by
    apply outsideLeaf _ hbw
    rw [hD, Finset.mem_insert, not_or]
    exact ⟨hwn, fun hwA => (Nat.ne_of_lt (((mem_isolatedMaximum b).mp hb).2 w hbw)) (hdeg w hwA)⟩
  have hDcard : D.card = A.card + 1 := by
    rw [hD, Finset.card_insert_of_notMem hxA]
  have hOutDegree (w : V) (hw : w ∉ D) : G.degree w = 1 := by
    obtain ⟨j, _, hj⟩ := hleaf w hw
    exact SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨j, hj.1, hj.2⟩
  have hOutCount : Fintype.card V - D.card ≤ (degreeAtMost G 1).card := by
    have hsub : Finset.univ \ D ⊆ degreeAtMost G 1 := by
      intro w hw
      simpa [degreeAtMost] using (hOutDegree w (Finset.mem_sdiff.mp hw).2).le
    simpa [Finset.card_sdiff_of_subset (Finset.subset_univ D)] using Finset.card_le_card hsub
  by_cases largeA : ∃ b ∈ A, b ≠ a
  · obtain ⟨b, hb, hba⟩ := largeA
    let A₁ := starBranch (G := G) x a
    let A₂ := starBranch (G := G) x b
    have disjoint : Disjoint A₁ A₂ := by
      apply Finset.disjoint_left.mpr
      intro t hta htb
      rcases (mem_starBranch x a t).mp hta with ht | ⟨hta₁, hta₂⟩
      · subst t
        rcases (mem_starBranch x b a).mp htb with h | ⟨_, h⟩
        · exact hba h.symm
        · exact (Nat.ne_of_lt (((mem_isolatedMaximum b).mp hb).2 a h)) (hdeg a ha)
      · rcases (mem_starBranch x b t).mp htb with ht | ⟨htb₁, htb₂⟩
        · subst t
          exact (Nat.ne_of_lt (((mem_isolatedMaximum a).mp ha).2 b hta₂)) (hdeg b hb)
        · exact hba ((markLeaf a ha t hta₂ hta₁).2 b htb₂.symm)
    have hx₁ : x ∉ A₁ := by
      intro hm
      exact ((mem_starBranch x a x).mp hm).elim (fun h => hxA (h.symm ▸ ha)) (fun h => h.1 rfl)
    have hx₂ : x ∉ A₂ := by
      intro hm
      exact ((mem_starBranch x b x).mp hm).elim (fun h => hxA (h.symm ▸ hb)) (fun h => h.1 rfl)
    have hc := Finset.card_le_univ (s := insert x (A₁ ∪ A₂))
    rw [Finset.card_insert_of_notMem (by simpa using And.intro hx₁ hx₂),
      Finset.card_union_of_disjoint disjoint,
      card_starBranch (hstar a ha).symm, card_starBranch (hstar b hb).symm,
      hdeg a ha, hdeg b hb] at hc
    refine ⟨⟨x, fun v hxv => ?_⟩, ?_⟩
    swap
    · have hsub : A ⊆ G.neighborFinset x := by
        intro w hw
        simpa using (hstar w hw).symm
      have hcount := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hcount
      omega
    by_cases hv : v ∈ A
    · have subset : Finset.univ.filter (fun w => G.dist v w < G.dist x w) ⊆ starBranch (G := G) x v :=
        fun w hw => closer_mem_starBranch tree hxv (markLeaf v hv) ((Finset.mem_filter.mp hw).2)
      have hle := Finset.card_le_card subset
      rw [card_starBranch hxv, hdeg v hv] at hle
      omega
    · have hvx : v ≠ x := hxv.ne.symm
      have hOut : v ∉ D := by simpa [hD] using And.intro hvx hv
      have leaf := outsideLeaf hOut hxv
      have subset : Finset.univ.filter (fun w => G.dist v w < G.dist x w) ⊆ {v} :=
        fun w hw => Finset.mem_singleton.mpr (closer_of_leaf tree leaf ((Finset.mem_filter.mp hw).2))
      have hle := Finset.card_le_card subset
      rw [Finset.card_singleton] at hle
      omega
  · have singleA : ∀ b ∈ A, b = a := fun b hb =>
      Classical.byContradiction (fun h => largeA ⟨b, hb, h⟩)
    have hax : G.Adj a x := hstar a ha
    have hxLeaf (w : V) (hxw : G.Adj x w) (hwa : w ≠ a) : LeafAt G.Adj w x := by
      apply outsideLeaf _ hxw
      rw [hD, Finset.mem_insert, not_or]
      exact ⟨hxw.ne.symm, fun h => hwa (singleA w h)⟩
    have disjoint : Disjoint (starBranch (G := G) x a) (starBranch (G := G) a x) := by
      apply Finset.disjoint_left.mpr
      intro t hta htx
      rcases (mem_starBranch x a t).mp hta with ht | ⟨hta₁, hta₂⟩
      · subst t
        rcases (mem_starBranch a x a).mp htx with h | ⟨h, _⟩
        · exact hax.ne h
        · exact h rfl
      · rcases (mem_starBranch a x t).mp htx with ht | ⟨_, htx₂⟩
        · exact hta₁ ht
        · exact hax.ne ((markLeaf a ha t hta₂ hta₁).2 x htx₂.symm).symm
    have hc := Finset.card_le_univ (s := starBranch (G := G) x a ∪ starBranch (G := G) a x)
    rw [Finset.card_union_of_disjoint disjoint, card_starBranch hax.symm, card_starBranch hax, hdeg a ha] at hc
    refine ⟨⟨a, fun v hav => ?_⟩, ?_⟩
    swap
    · have hAc : A.card = 1 := by
        apply Finset.card_eq_one.mpr
        refine ⟨a, ?_⟩
        ext w
        exact ⟨fun h => Finset.mem_singleton.mpr (singleA w h),
          fun h => (Finset.mem_singleton.mp h).symm ▸ ha⟩
      by_cases hxd : G.degree x ≤ 1
      · have hsub : Finset.univ \ A ⊆ degreeAtMost G 1 := by
          intro w hw
          have hwA := (Finset.mem_sdiff.mp hw).2
          by_cases hwx : w = x
          · subst w
            simpa [degreeAtMost] using hxd
          · have hwD : w ∉ D := by simpa [hD] using And.intro hwx hwA
            simpa [degreeAtMost] using (hOutDegree w hwD).le
        have hn := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hAc] at hn
        omega
      · omega
    by_cases hv : v = x
    · subst v
      have subset : Finset.univ.filter (fun w => G.dist x w < G.dist a w) ⊆ starBranch (G := G) a x :=
        fun w hw => closer_mem_starBranch tree hax hxLeaf ((Finset.mem_filter.mp hw).2)
      have hle := Finset.card_le_card subset
      rw [card_starBranch hax] at hle
      omega
    · have leaf := markLeaf a ha v hav hv
      have subset : Finset.univ.filter (fun w => G.dist v w < G.dist a w) ⊆ {v} :=
        fun w hw => Finset.mem_singleton.mpr (closer_of_leaf tree leaf ((Finset.mem_filter.mp hw).2))
      have hle := Finset.card_le_card subset
      rw [Finset.card_singleton] at hle
      omega

omit [DecidableEq V] in
private theorem upper_middle_degree_count (tree : G.IsTree) (D : Finset V)
    (dom : TotallyDominates G D) :
    Fintype.card V / 2 + 1 ≤ (degreeAtMost G 2).card := by
  classical
  let H := Finset.univ.filter (fun v => 2 < G.degree v)
  let L := degreeAtMost G 1
  have hsum : (∑ v, G.degree v) + L.card ≥ 2 * Fintype.card V + H.card := by
    have hlocal (v : V) : 2 + (if 2 < G.degree v then 1 else 0) ≤
        G.degree v + (if G.degree v ≤ 1 then 1 else 0) := by
      obtain ⟨w, _, hvw⟩ := dom v
      have hp := hvw.degree_pos_left
      split <;> split <;> omega
    have h := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hlocal v)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have count (p : V → Prop) [DecidablePred p] :
        (∑ v, if p v then (1 : Nat) else 0) = (Finset.univ.filter p).card := by
      rw [← Finset.sum_filter]
      simp
    rw [count (fun v => 2 < G.degree v), count (fun v => G.degree v ≤ 1)] at h
    change Fintype.card V * 2 + H.card ≤ (∑ v, G.degree v) + L.card at h
    omega
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have edges := tree.card_edgeFinset
  have partition : H.card + (degreeAtMost G 2).card = Fintype.card V := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v => 2 < G.degree v)
    simpa [H, degreeAtMost, not_lt] using h
  have hsub : L ⊆ degreeAtMost G 2 := by
    intro v hv
    have h : G.degree v ≤ 1 := by simpa [L, degreeAtMost] using hv
    simpa [degreeAtMost] using h.trans (by decide : 1 ≤ 2)
  have hle := Finset.card_le_card hsub
  omega

omit [DecidableEq V] in
private theorem upperMedian_exists [Nonempty V] :
    ∃ k, Fintype.card V / 2 + 1 ≤ (degreeAtMost G k).card :=
  by
    classical
    refine ⟨G.maxDegree, ?_⟩
    have he : degreeAtMost G G.maxDegree = Finset.univ := by
      ext v
      simp [degreeAtMost, G.degree_le_maxDegree]
    rw [he, Finset.card_univ]
    have hc : 0 < Fintype.card V := Fintype.card_pos
    omega


/-- The degree at the one-based index `floor(n / 2) + 1` in the degree sequence. -/
noncomputable def upperMedian [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : Nat := by
  classical
  exact Nat.find (upperMedian_exists (G := G))

theorem totalDomination_bound_377 (tree : G.IsTree) (order : 2 < Fintype.card V) :
    let : Nonempty V := tree.connected.nonempty
    (isolatedMaximum G).card + upperMedian G ≤ totalDominationNumber tree order := by
  classical
  let : Nonempty V := tree.connected.nonempty
  obtain ⟨D, dom, hcard⟩ := totalDominationNumber_spec tree order
  change (isolatedMaximum G).card + upperMedian G ≤ totalDominationNumber tree order
  rw [← hcard]
  have upper2 : upperMedian G ≤ 2 := Nat.find_min' _ (upper_middle_degree_count tree D dom)
  let A := isolatedMaximum G
  change A.card + upperMedian G ≤ D.card
  by_cases hA : A.Nonempty
  · by_cases htight : D.card < A.card + 2
    · have h1 := (tight_branch_bound tree D dom order hA htight).2
      have upper1 : upperMedian G ≤ 1 := Nat.find_min' _ h1
      obtain ⟨x, hx, hD, _, _⟩ := tight_domination_structure tree D dom hA htight
      rw [hD, Finset.card_insert_of_notMem hx]
      change A.card + upperMedian G ≤ A.card + 1
      omega
    · omega
  · have h0 : A.card = 0 := by simpa [Finset.nonempty_iff_ne_empty] using hA
    have hD := number_dom_enough tree D dom
    omega

noncomputable def centroids (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (IsTreeCentroid G)

omit [DecidableEq V] in
/-- Written on the Wall II, Conjecture 376. -/
theorem totalDomination_bound_376 (tree : G.IsTree)
    (order : 2 < Fintype.card V) :
    (isolatedMaximum G).card + (centroids G).card ≤ totalDominationNumber tree order := by
  classical
  obtain ⟨D, dom, hcard⟩ := totalDominationNumber_spec tree order
  rw [← hcard]
  have hc : (centroids G).card ≤ 2 := treeCentroid_card_le_two tree
  let A := isolatedMaximum G
  change A.card + (centroids G).card ≤ D.card
  by_cases hA : A.Nonempty
  · by_cases htight : D.card < A.card + 2
    · obtain ⟨c, hbranch⟩ := (tight_branch_bound tree D dom order hA htight).1
      have hc1 : (centroids G).card ≤ 1 := by
        apply Finset.card_le_one_iff.mpr
        intro u v hu hv
        have hu' : IsTreeCentroid G u := by simpa [centroids] using hu
        have hv' : IsTreeCentroid G v := by simpa [centroids] using hv
        exact (unique_treeCentroid_of_strict_branches tree hbranch hu').trans
          (unique_treeCentroid_of_strict_branches tree hbranch hv').symm
      obtain ⟨x, hx, hD, _, _⟩ := tight_domination_structure tree D dom hA htight
      rw [hD, Finset.card_insert_of_notMem hx]
      change A.card + (centroids G).card ≤ A.card + 1
      omega
    · omega
  · have h0 : A.card = 0 := by simpa [Finset.nonempty_iff_ne_empty] using hA
    have hD := number_dom_enough tree D dom
    omega

#print axioms totalDomination_bound_376
#print axioms totalDomination_bound_377
#print axioms tight_domination_structure
#print axioms tight_branch_bound

end Graffiti376
