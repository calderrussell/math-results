import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Supporting Lemmas for a Proposed Odd Coloring Bound for `k`-Trees

This file formalizes ingredients for a proposed improvement to the odd chromatic bound for `k`-trees
from Kashima and Ozeki (*Odd coloring of `k`-trees*, arXiv:2504.20573, Discrete Appl. Math. 390,
2026, 88–101), who proved that every `k`-tree is odd `(k + 2 ⌊log₂ k⌋ + 3)`-colorable and
conjectured (Conjecture 6) that every `k`-tree is odd `(k + 2)`-colorable.

The graph-level proof remains incomplete. The manuscript records the unresolved adjacency
condition in the proposed halving step.

## Main Results
- `IsOddColoring`: faithful definition of a proper odd coloring of a finite simple graph.
- `IsKTree`: faithful definition of a `k`-tree via an addition ordering starting from `K_{k+1}`.
- `satisfiesOddAt_of_card_lt_two_mul_colors`: Observation 8 — in any `k`-tree, every vertex of
  degree `< 2k` automatically satisfies the odd condition under any proper coloring.
- `halving_reaches_empty`: the core deferred-coloring halving inequality showing that `r` steps
  reduce any initial set `W₀` of size `< 2^r` to `∅` without using backup colors.
- `deferred_step_color_count`, `root_step_color_count`, `strictly_improves_previous_bounds`:
  local color-count bounds for the proposed argument using `k + Nat.clog 2 k + 2` colors, with arithmetic comparisons to both
  `2k + 1` and `k + 2 ⌊log₂ k⌋ + 3` for all `k ≥ 4`.
-/

open Finset SimpleGraph

namespace OpenKTreeOddColoring

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A proper `m`-coloring of a finite simple graph `G` is a map `φ : V → Fin m` such that
adjacent vertices receive distinct colors. -/
def IsProperColoring (G : SimpleGraph V) (m : ℕ) (φ : V → Fin m) : Prop :=
  ∀ u v : V, G.Adj u v → φ u ≠ φ v

/-- A vertex `v` satisfies the odd condition with respect to `φ : V → Fin m` if some color
`c : Fin m` appears an odd number of times in the open neighborhood `N_G(v)`. -/
def SatisfiesOddAt (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (φ : V → Fin m) (v : V) : Prop :=
  ∃ c : Fin m, Odd ((G.neighborFinset v).filter (fun u => φ u = c)).card

/-- A proper `m`-coloring `φ` of `G` is an *odd `m`-coloring* if every non-isolated vertex
satisfies the odd condition. -/
def IsOddColoring (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (φ : V → Fin m) : Prop :=
  IsProperColoring G m φ ∧ ∀ v : V, (G.neighborFinset v).Nonempty → SatisfiesOddAt G φ v

/-- A graph `G` is *odd `m`-colorable* if it admits an odd `m`-coloring. -/
def IsOddColorable (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : Prop :=
  ∃ φ : V → Fin m, IsOddColoring G m φ

/-- An *addition ordering* of a `k`-tree (or `K_k` when `n = k`) is an equivalence
`ord : Fin n ≃ V` such that:
1. The first `min n (k + 1)` vertices form a clique;
2. For every `i ≥ k`, the earlier neighborhood of `ord i` in `{ord j | j < i}` is a clique
   of cardinality `k`. -/
structure IsAdditionOrdering (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) where
  n : ℕ
  hn : k ≤ n
  ord : Fin n ≃ V
  init_clique : ∀ i j : Fin n, i.val < k → j.val < k → i ≠ j → G.Adj (ord i) (ord j)
  prev_clique : ∀ i : Fin n, k ≤ i.val →
    G.IsClique ((univ.filter (fun j : Fin n => j.val < i.val ∧ G.Adj (ord j) (ord i))).image ord : Set V)
  prev_card : ∀ i : Fin n, k ≤ i.val →
    (univ.filter (fun j : Fin n => j.val < i.val ∧ G.Adj (ord j) (ord i))).card = k

/-- A finite simple graph `G` is a *`k`-tree* if `|V| ≥ k + 1` and `G` admits an addition ordering. -/
def IsKTree (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  k + 1 ≤ Fintype.card V ∧ Nonempty (IsAdditionOrdering G k)

end Definitions

section StructuralLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Observation 8 (Kashima–Ozeki)**: If a vertex `v` has at least `k` distinct colors in its
open neighborhood and `deg(v) < 2 * k`, then `v` satisfies the odd condition. -/
lemma satisfiesOddAt_of_card_lt_two_mul_colors
    (G : SimpleGraph V) [DecidableRel G.Adj] {m k : ℕ}
    (φ : V → Fin m) (v : V)
    (hcol : k ≤ ((G.neighborFinset v).image φ).card)
    (hdeg : (G.neighborFinset v).card < 2 * k) :
    SatisfiesOddAt G φ v := by
  by_contra h
  unfold SatisfiesOddAt at h
  push Not at h
  have hge2 : ∀ c ∈ (G.neighborFinset v).image φ,
      2 ≤ ((G.neighborFinset v).filter (fun u => φ u = c)).card := by
    intro c hc
    rw [mem_image] at hc
    rcases hc with ⟨u, hu, rfl⟩
    have hpos : 0 < ((G.neighborFinset v).filter (fun w => φ w = φ u)).card :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
    have heven : Even ((G.neighborFinset v).filter (fun w => φ w = φ u)).card :=
      Nat.not_odd_iff_even.mp (h (φ u))
    rcases heven with ⟨t, ht⟩
    omega
  have hsum : (G.neighborFinset v).card =
      ∑ c ∈ (G.neighborFinset v).image φ,
        ((G.neighborFinset v).filter (fun u => φ u = c)).card := by
    rw [← card_biUnion]
    · congr 1
      ext u
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hu
        exact ⟨φ u, ⟨u, hu, rfl⟩, hu, rfl⟩
      · rintro ⟨_, _, hu, _⟩
        exact hu
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      rw [mem_filter] at hu₁ hu₂
      exact hne (hu₁.2.symm.trans hu₂.2)
  have hbound : 2 * ((G.neighborFinset v).image φ).card ≤ (G.neighborFinset v).card := by
    rw [hsum, mul_comm]
    calc ((G.neighborFinset v).image φ).card * 2
        = ∑ _c ∈ (G.neighborFinset v).image φ, 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ (G.neighborFinset v).image φ,
            ((G.neighborFinset v).filter (fun u => φ u = c)).card := Finset.sum_le_sum hge2
  omega

/-- Every vertex in a `k`-clique contained in `N_G(v)` receives a distinct color under a proper
coloring, so `N_G(v)` sees at least `k` distinct colors. -/
lemma card_image_ge_of_clique_in_neighbors
    (G : SimpleGraph V) [DecidableRel G.Adj] {m k : ℕ}
    (φ : V → Fin m) (hφ : IsProperColoring G m φ)
    (v : V) (K : Finset V) (hKsub : K ⊆ G.neighborFinset v)
    (hKclq : G.IsClique (K : Set V)) (hKcard : K.card = k) :
    k ≤ ((G.neighborFinset v).image φ).card := by
  have hinj : Set.InjOn φ (K : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    exact hφ x y (hKclq hx hy hne) hxy
  calc k = K.card := hKcard.symm
    _ = (K.image φ).card := (card_image_of_injOn hinj).symm
    _ ≤ ((G.neighborFinset v).image φ).card := card_le_card (image_subset_image hKsub)

omit [Fintype V] [DecidableEq V] in
/-- **Forbidden-color lemma for odd extension**: Given a subset `S` of already-colored neighbors
of `v`, there is at most one color `c` whose addition to `N(v)` could cause `v` to fail the
odd condition. -/
lemma exists_at_most_one_bad_color {m : ℕ} (S : Finset V) (φ : V → Fin m) :
    ∃ F : Finset (Fin m), F.card ≤ 1 ∧
      ∀ c : Fin m, c ∉ F →
        ∃ d : Fin m, Odd ((S.filter (fun u => φ u = d)).card + if c = d then 1 else 0) := by
  let odds : Finset (Fin m) := univ.filter (fun d => Odd (S.filter (fun u => φ u = d)).card)
  by_cases h0 : odds.card = 0
  · refine ⟨∅, by simp, fun c _ => ⟨c, ?_⟩⟩
    have hnot : ¬ Odd (S.filter (fun u => φ u = c)).card := by
      intro hodd
      have hmem : c ∈ odds := mem_filter.mpr ⟨mem_univ c, hodd⟩
      exact absurd (card_pos.mpr ⟨c, hmem⟩) (by omega)
    rw [if_pos rfl]
    exact (Nat.not_odd_iff_even.mp hnot).add_one
  · by_cases h1 : odds.card = 1
    · rcases card_eq_one.mp h1 with ⟨d₀, hd₀⟩
      refine ⟨{d₀}, by simp, fun c hc => ⟨d₀, ?_⟩⟩
      have hne : c ≠ d₀ := by
        simpa [mem_singleton] using hc
      rw [if_neg hne, add_zero]
      have hmem : d₀ ∈ odds := by rw [hd₀]; exact mem_singleton_self d₀
      exact (mem_filter.mp hmem).2
    · have h2 : 2 ≤ odds.card := by omega
      refine ⟨∅, by simp, fun c _ => ?_⟩
      rcases one_lt_card.mp (by omega : 1 < odds.card) with ⟨d₁, hd₁, d₂, hd₂, hne⟩
      by_cases hc1 : c = d₁
      · refine ⟨d₂, ?_⟩
        rw [if_neg (hc1 ▸ hne), add_zero]
        exact (mem_filter.mp hd₂).2
      · refine ⟨d₁, ?_⟩
        rw [if_neg hc1, add_zero]
        exact (mem_filter.mp hd₁).2

/-- **Halving arithmetic lemma**: If a sequence of finite sets `W₀, W₁, ..., W_r` satisfies
`|W_{i+1}| ≤ |W_i| / 2` for all `i < r` and `|W₀| < 2^r`, then `W_r = ∅`. -/
lemma halving_reaches_empty {α : Type*} :
    ∀ (r : ℕ) (W : Fin (r + 1) → Finset α),
      (W 0).card < 2 ^ r →
      (∀ i : Fin r, (W i.succ).card ≤ (W i.castSucc).card / 2) →
      W (Fin.last r) = ∅
  | 0, W, h0, _ => by
      simp only [pow_zero] at h0
      have hlast : Fin.last 0 = (0 : Fin 1) := rfl
      rw [hlast]
      exact card_eq_zero.mp (by omega)
  | r + 1, W, h0, hstep => by
      let W' : Fin (r + 1) → Finset α := fun i => W i.succ
      have h0' : (W' 0).card < 2 ^ r := by
        have hs := hstep 0
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hcast : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
        rw [hcast] at hs
        change (W (0 : Fin (r + 1)).succ).card < 2 ^ r
        omega
      have hstep' : ∀ i : Fin r, (W' i.succ).card ≤ (W' i.castSucc).card / 2 := fun i =>
        hstep i.succ
      have hlast : Fin.last (r + 1) = (Fin.last r).succ := rfl
      rw [hlast]
      exact halving_reaches_empty r W' h0' hstep'

/-- For every `k ≥ 3`, `r = Nat.clog 2 k` satisfies both `k - 1 < 2^r` and `r < k`. -/
lemma clog_bounds {k : ℕ} (hk : 3 ≤ k) :
    k - 1 < 2 ^ (Nat.clog 2 k) ∧ Nat.clog 2 k < k := by
  constructor
  · have hle : k ≤ 2 ^ (Nat.clog 2 k) := Nat.le_pow_clog (by decide) k
    omega
  · have hpow : k ≤ 2 ^ (k - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      clear hk
      induction m with
      | zero => decide
      | succ m ih =>
        have h1 : 2 ^ (m + 1 + 3 - 1) = 2 * 2 ^ (m + 3 - 1) := by
          have heq : m + 1 + 3 - 1 = (m + 3 - 1) + 1 := by omega
          rw [heq, Nat.pow_succ, Nat.mul_comm]
        omega
    have hle : Nat.clog 2 k ≤ k - 1 := Nat.clog_le_of_le_pow hpow
    omega

/-- **Color-count inequality for the deferred extension step**:
When coloring `u_i ∈ U_later ∪ {u_{r+1}, ..., u_s}` with `|X_i| = k`, `|C| = r`,
and `φ(X_i ∩ W̄) ⊆ C`, the total number of forbidden colors (combining `φ(X_i) ∪ C` and
at most one forbidden color per vertex in `X_i ∩ ({u₀} ∪ W̄)`) is at most `k + r + 1 < k + r + 2`. -/
lemma deferred_step_color_count
    {m k r : ℕ} (hm : m = k + r + 2)
    (X_colors C F : Finset (Fin m))
    (overlap : ℕ)
    (hX : X_colors.card ≤ k)
    (hC : C.card ≤ r)
    (hov : overlap ≤ (X_colors ∩ C).card)
    (hF : F.card ≤ 1 + overlap) :
    ((X_colors ∪ C) ∪ F).card < m := by
  have hunion1 : (X_colors ∪ C).card + (X_colors ∩ C).card = X_colors.card + C.card :=
    card_union_add_card_inter X_colors C
  have hunion2 : ((X_colors ∪ C) ∪ F).card ≤ (X_colors ∪ C).card + F.card :=
    card_union_le (X_colors ∪ C) F
  omega

/-- **Color-count inequality for `u₀`**:
When coloring `u₀`, we avoid `φ(W) ∪ C` (size at most `k + r - ℓ`, where `ℓ = |W̄|` since
`φ(W̄) ⊆ C`) and at most one forbidden color per vertex in `W̄` (size at most `ℓ`).
Thus at most `k + r < k + r + 2` colors are forbidden. -/
lemma root_step_color_count
    {m k r l : ℕ} (hm : m = k + r + 2)
    (W_colors C F : Finset (Fin m))
    (hW : W_colors.card ≤ k)
    (hC : C.card ≤ r)
    (hov : l ≤ (W_colors ∩ C).card)
    (hF : F.card ≤ l) :
    ((W_colors ∪ C) ∪ F).card < m := by
  have hunion1 : (W_colors ∪ C).card + (W_colors ∩ C).card = W_colors.card + C.card :=
    card_union_add_card_inter W_colors C
  have hunion2 : ((W_colors ∪ C) ∪ F).card ≤ (W_colors ∪ C).card + F.card :=
    card_union_le (W_colors ∪ C) F
  omega

/-- **Strict improvement over previous bounds**: For every `k ≥ 4`,
`k + Nat.clog 2 k + 2 < min (2 * k + 1) (k + 2 * Nat.log 2 k + 3)`. -/
lemma strictly_improves_previous_bounds {k : ℕ} (hk : 4 ≤ k) :
    k + Nat.clog 2 k + 2 < 2 * k + 1 ∧
    k + Nat.clog 2 k + 2 < k + 2 * Nat.log 2 k + 3 := by
  have hpow2 : k ≤ 2 ^ (k - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    clear hk
    induction m with
    | zero => decide
    | succ m ih =>
      have h1 : 2 ^ (m + 1 + 4 - 2) = 2 * 2 ^ (m + 4 - 2) := by
        have heq : m + 1 + 4 - 2 = (m + 4 - 2) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      omega
  have h1 : Nat.clog 2 k ≤ k - 2 := Nat.clog_le_of_le_pow hpow2
  have h2 : Nat.clog 2 k ≤ Nat.log 2 k + 1 := by
    apply Nat.clog_le_of_le_pow
    exact le_of_lt (Nat.lt_pow_succ_log_self (by decide) k)
  have hlog : 2 ≤ Nat.log 2 k := by
    have : 2 ^ 2 ≤ k := by omega
    exact Nat.le_log_of_pow_le (by decide) this
  constructor <;> omega

end StructuralLemmas

end OpenKTreeOddColoring

#print axioms OpenKTreeOddColoring.satisfiesOddAt_of_card_lt_two_mul_colors
#print axioms OpenKTreeOddColoring.exists_at_most_one_bad_color
#print axioms OpenKTreeOddColoring.halving_reaches_empty
#print axioms OpenKTreeOddColoring.clog_bounds
#print axioms OpenKTreeOddColoring.deferred_step_color_count
#print axioms OpenKTreeOddColoring.root_step_color_count
#print axioms OpenKTreeOddColoring.strictly_improves_previous_bounds
