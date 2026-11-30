import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Finset.Card

namespace Graffiti361

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem path_edist (hG : G.IsTree) {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) : G.edist a b = p.length := by
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist a b
  have heq : p = q := congrArg Subtype.val
    ((hG.isAcyclic.subsingleton_path a b).elim (⟨p, hp⟩ : G.Path a b) ⟨q, hq⟩)
  rw [heq, hlen, (hG.connected a b).coe_dist_eq_edist]

theorem append_reverse_isPath_of_snd_ne (hG : G.IsAcyclic) {m a b : V}
    {p : G.Walk m a} {q : G.Walk m b} (hp : p.IsPath) (hq : q.IsPath)
    (hs : p.snd ≠ q.snd) : (p.reverse.append q).IsPath := by
  classical
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append']
  refine ⟨hp.reverse.support_nodup, hq.support_nodup.tail, ?_⟩
  intro z hzp hzq
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzp
  have hzq' : z ∈ q.support := List.mem_of_mem_tail hzq
  have hzm : z ≠ m := by
    intro heq
    subst z
    exact (List.nodup_cons.mp (q.cons_tail_support ▸ hq.support_nodup)).1 hzq
  -- Paths to an intersection vertex share the same initial step.
  have heq : p.takeUntil z hzp = q.takeUntil z hzq' := congrArg Subtype.val
    ((hG.subsingleton_path m z).elim (⟨_, hp.takeUntil hzp⟩ : G.Path m z)
      ⟨_, hq.takeUntil hzq'⟩)
  apply hs
  simpa only [SimpleGraph.Walk.snd_takeUntil hzm] using
    congrArg (fun w : G.Walk m z => w.snd) heq

/-- Two distinct center vertices of a finite tree are adjacent. -/
theorem adj_of_mem_treeCenter [Finite V] (hG : G.IsTree) {a b : V}
    (ha : a ∈ G.center) (hb : b ∈ G.center) (hab : a ≠ b) : G.Adj a b := by
  by_contra hnot
  obtain ⟨w, hw, hwlen⟩ := hG.connected.exists_path_of_dist a b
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
  have hplen : p.length = 1 := rfl
  have hs : p.snd ≠ q.snd := by
    change a ≠ q.snd
    intro heq
    have hnodup : ((w.tail.cons (w.adj_snd hn)).support).Nodup := by
      simpa only [w.cons_tail_eq hn] using hw.support_nodup
    have hnotmem : a ∉ q.support := (List.nodup_cons.mp hnodup).1
    exact hnotmem (heq ▸ List.mem_of_mem_tail (SimpleGraph.Walk.snd_mem_tail_support hqn))
  -- The path to a farthest vertex from m starts away from at least one endpoint.
  obtain ⟨z, hz⟩ := G.exists_edist_eq_eccent_of_finite m
  obtain ⟨r, hr, _⟩ := hG.connected.exists_path_of_dist m z
  have hm : G.radius ≤ G.eccent m := G.radius_le_eccent
  have ha' : G.edist a z ≤ G.radius := (G.mem_center_iff a).mp ha ▸ G.edist_le_eccent
  have hb' : G.edist b z ≤ G.radius := (G.mem_center_iff b).mp hb ▸ G.edist_le_eccent
  have hz' : G.eccent m = (r.length : ℕ∞) := hz.symm.trans (path_edist hG hr)
  by_cases hpr : p.snd = r.snd
  · have hqr : q.snd ≠ r.snd := fun h => hs (hpr.trans h.symm)
    have hdist := path_edist hG (append_reverse_isPath_of_snd_ne hG.isAcyclic hq hr hqr)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hdist
    rw [hdist] at hb'
    rw [hz'] at hm
    have hle : q.length + r.length ≤ r.length := by
      exact_mod_cast hb'.trans hm
    omega
  · have hdist := path_edist hG (append_reverse_isPath_of_snd_ne hG.isAcyclic hp hr hpr)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hdist
    rw [hdist] at ha'
    rw [hz'] at hm
    have hle : p.length + r.length ≤ r.length := by
      exact_mod_cast ha'.trans hm
    omega

/-- The center of a finite tree has at most two vertices. -/
theorem treeCenter_card_le_two [Fintype V] (hG : G.IsTree)
    [DecidablePred (· ∈ G.center)] :
    (Finset.univ.filter (· ∈ G.center)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  have eab := adj_of_mem_treeCenter hG ha' hb' hab
  have eac := adj_of_mem_treeCenter hG ha' hc' hac
  have ebc := adj_of_mem_treeCenter hG hb' hc' hbc
  let p := ebc.toWalk.cons eab
  have hp : p.IsPath := (SimpleGraph.Walk.IsPath.of_adj ebc).cons (by simp [hab, hac])
  have hc_mem : c ∈ p.support := p.end_mem_support
  exact hbc (by simpa [p, SimpleGraph.Walk.snd_cons] using
    (hG.isAcyclic.eq_snd_of_adj_start hp eac hc_mem).symm)

#print axioms treeCenter_card_le_two

end Graffiti361
