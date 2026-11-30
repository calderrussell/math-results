import TreeCenter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Graffiti361

open Finset

universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem path_dist (tree : G.IsTree) {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) : G.dist a b = p.length := by
  exact_mod_cast ((tree.connected a b).coe_dist_eq_edist.trans (path_edist tree hp))

private theorem dist_add_of_snd_ne (tree : G.IsTree) {m a b : V}
    {p : G.Walk m a} {q : G.Walk m b} (hp : p.IsPath) (hq : q.IsPath)
    (hne : p.snd ≠ q.snd) : G.dist a b = G.dist m a + G.dist m b := by
  rw [path_dist tree (append_reverse_isPath_of_snd_ne tree.isAcyclic hp hq hne),
    SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
    path_dist tree hp, path_dist tree hq]

private theorem split_path_at_first_step (tree : G.IsTree) {a b : V}
    (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    ∃ (m : V) (p : G.Walk m a) (q : G.Walk m b),
      p.IsPath ∧ q.IsPath ∧ p.snd ≠ q.snd ∧ 0 < G.dist m a ∧ 0 < G.dist m b := by
  obtain ⟨w, hw, hwlen⟩ := tree.connected.exists_path_of_dist a b
  have hlong : 1 < w.length := by
    have hnz : w.length ≠ 0 := fun h => hab (SimpleGraph.Walk.eq_of_length_eq_zero h)
    have hno : w.length ≠ 1 := by
      rw [hwlen]
      exact fun h => hnot (SimpleGraph.dist_eq_one_iff_adj.mp h)
    omega
  have hn : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne hab
  let m := w.snd
  let p : G.Walk m a := (w.adj_snd hn).symm.toWalk
  let q : G.Walk m b := w.tail
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.of_adj _
  have hq : q.IsPath := by
    have hw' : (w.tail.cons (w.adj_snd hn)).IsPath := by
      simpa only [w.cons_tail_eq hn] using hw
    exact hw'.of_cons
  have hlen : q.length + 1 = w.length := w.length_tail_add_one hn
  have hqn : ¬ q.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hs : p.snd ≠ q.snd := by
    change a ≠ q.snd
    intro heq
    have hnodup : ((w.tail.cons (w.adj_snd hn)).support).Nodup := by
      simpa only [w.cons_tail_eq hn] using hw.support_nodup
    have hnotmem : a ∉ q.support := (List.nodup_cons.mp hnodup).1
    exact hnotmem (heq ▸ List.mem_of_mem_tail (SimpleGraph.Walk.snd_mem_tail_support hqn))
  exact ⟨m, p, q, hp, hq, hs, by rw [path_dist tree hp]; change 0 < 1; decide,
    by rw [path_dist tree hq]; omega⟩

/-- A vertex minimizing the sum of its distances to all vertices. -/
def IsTreeCentroid [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u, ∑ w, G.dist v w ≤ ∑ w, G.dist u w

/-- Distinct minimizers of total distance in a finite tree are adjacent. -/
theorem adj_of_treeCentroids [Fintype V] (tree : G.IsTree) {a b : V}
    (ha : IsTreeCentroid G a) (hb : IsTreeCentroid G b) (hab : a ≠ b) : G.Adj a b := by
  by_contra hnot
  obtain ⟨m, p, q, hp, hq, hs, hα, hβ⟩ := split_path_at_first_step tree hab hnot
  let α := G.dist m a
  let β := G.dist m b
  have pointwise (z : V) :
      (α + β) * G.dist m z ≤ β * G.dist a z + α * G.dist b z := by
    obtain ⟨r, hr, _⟩ := tree.connected.exists_path_of_dist m z
    have triA := tree.connected.dist_triangle (u := m) (v := a) (w := z)
    have triB := tree.connected.dist_triangle (u := m) (v := b) (w := z)
    by_cases hpr : p.snd = r.snd
    · have eqB := dist_add_of_snd_ne tree hq hr (show q.snd ≠ r.snd from
        fun h => hs (hpr.trans h.symm))
      have ineq := Nat.mul_le_mul_left β triA
      change G.dist b z = β + G.dist m z at eqB
      change β * G.dist m z ≤ β * (α + G.dist a z) at ineq
      rw [eqB]
      calc
        _ = β * G.dist m z + α * G.dist m z := by rw [Nat.add_mul, Nat.add_comm]
        _ ≤ β * (α + G.dist a z) + α * G.dist m z := Nat.add_le_add_right ineq _
        _ = _ := by simp only [Nat.mul_add]; rw [Nat.mul_comm β α]; ac_rfl
    · have eqA := dist_add_of_snd_ne tree hp hr hpr
      have ineq := Nat.mul_le_mul_left α triB
      change G.dist a z = α + G.dist m z at eqA
      change α * G.dist m z ≤ α * (β + G.dist b z) at ineq
      rw [eqA]
      calc
        _ = β * G.dist m z + α * G.dist m z := by rw [Nat.add_mul, Nat.add_comm]
        _ ≤ β * G.dist m z + α * (β + G.dist b z) := Nat.add_le_add_left ineq _
        _ = _ := by simp only [Nat.mul_add]; rw [Nat.mul_comm α β]; ac_rfl
  have strict :
      (∑ z, (α + β) * G.dist m z) <
        ∑ z, (β * G.dist a z + α * G.dist b z) := by
    apply Finset.sum_lt_sum (fun z _ => pointwise z)
    refine ⟨m, Finset.mem_univ m, ?_⟩
    have hp' : 0 < α := hα
    have hq' : 0 < β := hβ
    rw [SimpleGraph.dist_self, Nat.mul_zero, SimpleGraph.dist_comm (u := a) (v := m),
      SimpleGraph.dist_comm (u := b) (v := m)]
    exact Nat.add_pos_left (Nat.mul_pos hq' hp') _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at strict
  have leA := Nat.mul_le_mul_left β (ha m)
  have leB := Nat.mul_le_mul_left α (hb m)
  have hcombine := Nat.add_le_add leA leB
  rw [← Nat.add_mul, Nat.add_comm β α] at hcombine
  exact (not_lt_of_ge hcombine) strict

/-- At most two vertices minimize the sum of distances in a finite tree. -/
theorem treeCentroid_card_le_two [Fintype V] (tree : G.IsTree)
    [DecidablePred (IsTreeCentroid G)] : (Finset.univ.filter (IsTreeCentroid G)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  have eab := adj_of_treeCentroids tree ha' hb' hab
  have eac := adj_of_treeCentroids tree ha' hc' hac
  have ebc := adj_of_treeCentroids tree hb' hc' hbc
  let p := ebc.toWalk.cons eab
  have hp : p.IsPath := (SimpleGraph.Walk.IsPath.of_adj ebc).cons (by simp [hab, hac])
  exact hbc (by simpa [p, SimpleGraph.Walk.snd_cons] using
    (tree.isAcyclic.eq_snd_of_adj_start hp eac p.end_mem_support).symm)

#print axioms treeCentroid_card_le_two

/-- If every branch at a vertex contains strictly less than half the vertices,
it is the unique minimizer of the sum of distances. -/
theorem unique_treeCentroid_of_strict_branches [Fintype V] (tree : G.IsTree) {c u : V}
    [∀ (v : V), DecidablePred fun w => G.dist v w < G.dist c w]
    (branch : ∀ v, G.Adj c v →
      2 * (Finset.univ.filter fun w => G.dist v w < G.dist c w).card < Fintype.card V)
    (hu : IsTreeCentroid G u) : u = c := by
  by_contra hne
  obtain ⟨p, hp, hp_len⟩ := tree.connected.exists_path_of_dist c u
  have hpn := SimpleGraph.Walk.not_nil_of_ne (p := p) (Ne.symm hne)
  let v := p.snd
  let l := G.dist c u
  let B (z : V) := G.dist v z < G.dist c z
  have hl : 0 < l := by
    rw [show l = G.dist c u from rfl, ← hp_len]
    exact SimpleGraph.Walk.not_nil_iff_lt_length.mp hpn
  have hhalf := branch v (p.adj_snd hpn)
  have outside (z : V) (hz : ¬ B z) : G.dist u z = l + G.dist c z := by
    obtain ⟨r, hr, _⟩ := tree.connected.exists_path_of_dist c z
    have hstarts : p.snd ≠ r.snd := by
      intro heq
      have hrn : ¬ r.Nil := by
        intro hnil
        have hs : r.snd = c := by cases hnil; rfl
        exact (p.adj_snd hpn).ne (heq.trans hs).symm
      have hrt : r.tail.IsPath := by
        have hrc : (r.tail.cons (r.adj_snd hrn)).IsPath := by
          simpa only [r.cons_tail_eq hrn] using hr
        exact hrc.of_cons
      apply hz
      dsimp [B, v]
      rw [heq, path_dist tree hrt, path_dist tree hr, ← r.length_tail_add_one hrn]
      omega
    exact dist_add_of_snd_ne tree hp hr hstarts
  have inside (z : V) : G.dist c z ≤ l + G.dist u z :=
    tree.connected.dist_triangle
  let A := Finset.univ.filter B
  let A' := Finset.univ.filter fun z => ¬ B z
  have merge (f : V → Nat) : ∑ z ∈ A, f z + ∑ z ∈ A', f z = ∑ z, f z :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hcounts : A.card + A'.card = Fintype.card V := by
    simpa [A, A'] using Finset.card_filter_add_card_filter_not (s := Finset.univ) B
  have hsize : A.card < A'.card := by
    change 2 * A.card < Fintype.card V at hhalf
    omega
  have ineqA : (∑ z ∈ A, G.dist c z) ≤ A.card * l + ∑ z ∈ A, G.dist u z := by
    calc
      _ ≤ ∑ z ∈ A, (l + G.dist u z) := Finset.sum_le_sum (fun z _ => inside z)
      _ = _ := by rw [Finset.sum_add_distrib]; simp [Nat.mul_comm]
  have ineqA' : (∑ z ∈ A', G.dist c z) + A'.card * l ≤ ∑ z ∈ A', G.dist u z := by
    calc
      _ = ∑ z ∈ A', (G.dist c z + l) := by rw [Finset.sum_add_distrib]; simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun z hz => by
        rw [outside z (Finset.mem_filter.mp hz).2, Nat.add_comm])
  have strict := Nat.mul_lt_mul_of_pos_right hsize hl
  have hmin := hu c
  rw [← merge (G.dist c), ← merge (G.dist u)] at hmin
  omega

#print axioms unique_treeCentroid_of_strict_branches


end Graffiti361
