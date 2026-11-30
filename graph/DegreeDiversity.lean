import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace Graffiti379

open Finset

/-- Degrees witnessed away from the two distinguished values 1 and Δ can be
charged to a selected nonrepresentative or to one unit of outside excess. -/
theorem diversity_le_selected_add_excess {V : Type*} [Fintype V] [DecidableEq V]
    (deg : V → Nat) (D A : Finset V) (Δ : Nat)
    (positive : ∀ v, 0 < deg v) (constant : ∀ v ∈ A, deg v = Δ) :
    (univ.image deg).card ≤ (D \ A).card + (∑ v ∈ Dᶜ, (deg v - 1)) + 2 := by
  classical
  let U := Dᶜ.filter fun v => deg v ≠ 1
  have cover : univ.image deg ⊆ ((D \ A).image deg ∪ U.image deg) ∪ {1, Δ} := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    by_cases hvA : v ∈ A
    · simp [constant v hvA]
    by_cases hvD : v ∈ D
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hvD, hvA⟩)))
    by_cases h1 : deg v = 1
    · simp [h1]
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_compl.mpr hvD, h1⟩)))
  have uBound : U.card ≤ ∑ v ∈ Dᶜ, (deg v - 1) := by
    rw [show U = Dᶜ.filter (fun v => deg v ≠ 1) from rfl, card_filter]
    exact sum_le_sum fun v _ => by
      by_cases hv : deg v = 1 <;> simp [hv]
      have := positive v
      omega
  have pairBound : ({1, Δ} : Finset Nat).card ≤ 2 :=
    calc
      _ ≤ ({Δ} : Finset Nat).card + 1 := card_insert_le _ _
      _ = _ := by simp
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ((D \ A).image deg ∪ U.image deg).card + ({1, Δ} : Finset Nat).card := card_union_le _ _
    _ ≤ ((D \ A).image deg).card + (U.image deg).card + 2 :=
      Nat.add_le_add (card_union_le _ _) pairBound
    _ ≤ _ := by
      have hD := card_image_le (s := D \ A) (f := deg)
      have hU := card_image_le (s := U) (f := deg)
      omega

/-- A positive degree function bounded by Δ takes at most Δ distinct values. -/
theorem diversity_le_max {V : Type*} [Fintype V] (deg : V → Nat) (Δ : Nat)
    (positive : ∀ v, 0 < deg v) (bounded : ∀ v, deg v ≤ Δ) :
    (univ.image deg).card ≤ Δ := by
  classical
  let pred : Nat → Nat := fun n => n - 1
  have inj : Set.InjOn pred ((univ.image deg : Finset Nat) : Set Nat) := by
    intro x hx y hy he
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    have := positive a
    have := positive b
    dsimp [pred] at he
    omega
  have subset : (univ.image deg).image pred ⊆ range Δ := by
    intro x hx
    obtain ⟨_, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    rw [mem_range]
    have := positive v
    have := bounded v
    dsimp [pred]
    omega
  simpa [card_image_of_injOn inj] using card_le_card subset

/-- Arithmetic in the case of one or more missed degree-Δ representatives. -/
theorem missing_bound {a d missed extra delta variety : Nat}
    (hdelta : 2 ≤ delta) (hmiss : 1 ≤ missed) (hcard : a + extra = d + missed)
    (hroom : (delta - 1) * missed + 1 ≤ extra) (hv : variety ≤ delta) :
    3 * a + variety ≤ 3 * d := by
  have hfactor : delta - 1 = (delta - 2) + 1 := by omega
  rw [hfactor, Nat.add_mul, Nat.one_mul] at hroom
  have hgain : delta - 2 ≤ (delta - 2) * missed := by
    simpa using Nat.mul_le_mul_left (delta - 2) hmiss
  omega

#print axioms diversity_le_selected_add_excess
end Graffiti379
