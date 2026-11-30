import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PackingMarks

open Finset

theorem select_distinct_marks {V E : Type} [Fintype V] [DecidableEq E]
    (eligible : V → Finset E) (two : ∀ x, (eligible x).card = 2)
    (multiplicity : ∀ (s : Finset V) (e : E),
      (s.filter fun v => e ∈ eligible v).card ≤ 2) :
    ∃ mark : V → E, Function.Injective mark ∧ ∀ x, mark x ∈ eligible x := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' eligible).mp
  intro s
  let incidences := s.sigma eligible
  have incidence_count : incidences.card = 2 * s.card := by
    simp [incidences, Finset.card_sigma, two, Nat.mul_comm]
  have fiber_count (e : E) :
      (incidences.filter fun pair => pair.2 = e).card ≤ 2 := by
    apply le_trans _ (multiplicity s e)
    refine Finset.card_le_card_of_injOn (fun pair => pair.1) ?_ ?_
    · intro pair hp
      simp only [mem_coe, mem_filter, incidences, mem_sigma] at hp ⊢
      exact ⟨hp.1.1, hp.2 ▸ hp.1.2⟩
    · intro a ha b hb h
      simp only [mem_coe, mem_filter] at ha hb
      obtain ⟨v, ea⟩ := a
      obtain ⟨w, eb⟩ := b
      dsimp at h ha hb
      subst w
      rw [ha.2, hb.2]
  have projects : (incidences : Set (Σ _ : V, E)).MapsTo
      (fun pair => pair.2) (s.biUnion eligible) := by
    intro pair hp
    simp only [mem_coe, incidences, mem_sigma] at hp
    exact mem_biUnion.mpr ⟨pair.1, hp.1, hp.2⟩
  have count := Finset.card_eq_sum_card_fiberwise projects
  have upper : incidences.card ≤ 2 * (s.biUnion eligible).card := by
    rw [count]
    calc
      _ ≤ ∑ e ∈ s.biUnion eligible, 2 := Finset.sum_le_sum (fun e _ => fiber_count e)
      _ = _ := by simp [Nat.mul_comm]
  omega

#print axioms select_distinct_marks

end PackingMarks
