import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fin.VecNotation

/-!
# Disproof of Conjecture 1.8 of Ferrero–Hall–Hogben–Hunnell–Small (arXiv:2511.16335)

Conjecture 1.8 of Ferrero, Hall, Hogben, Hunnell, and Small
("Zero forcing propagation time intervals and graphs with fixed propagation time",
arXiv:2511.16335, November 2025) asserts that every connected graph with fixed
standard zero forcing propagation time equal to 1 (i.e. every minimal zero forcing
set forces the whole graph in a single round) is a *standard fast join* (either a
complete graph or a graph join of two or more nonempty subgraphs of a prescribed
form).

We disprove this conjecture with a two-parameter infinite family of connected
non-join counterexamples: for every `r ≥ 3` and every `a, b : Fin r → ℕ` with
`a i ≥ 2` and `b j ≥ 2`, the independent-set blow-up `crownBlowup r a b` of the
crown graph `S_r = K_{r,r} - M` is connected, has a connected complement (so it is
neither complete nor a graph join, hence not a standard fast join), satisfies
`Z(G) = |V(G)| - 4`, and has propagation time **exactly 1** for *every* proper
zero forcing set (hence `EPTS(G) = PTS(G) = {1}`).

The smallest member (`r = 3`, `a = b = 2`) is the 12-vertex 4-regular circulant
graph `C₆[2K₁] ≅ Circ(12; {1, 5})`, and varying `a 0` yields counterexamples of
every integer order `N ≥ 12`.
-/

namespace OpenZeroForcingFixedPt

open SimpleGraph

section ZeroForcing

variable {V : Type*} (G : SimpleGraph V)

/-- Under the standard zero forcing color-change rule, `u` forces `w` relative to
the current blue set `B` when `u ∈ B`, `w ∉ B`, `u` is adjacent to `w`, and `w`
is the unique neighbor of `u` outside `B`. -/
def CanForce (B : Set V) (u w : V) : Prop :=
  u ∈ B ∧ w ∉ B ∧ G.Adj u w ∧ ∀ v, G.Adj u v → v ∉ B → v = w

/-- One simultaneous round of standard zero forcing from the blue set `B`. -/
def zfStep (B : Set V) : Set V :=
  B ∪ {w | ∃ u, CanForce G B u w}

/-- The blue set after `t` simultaneous rounds of standard zero forcing. -/
def zfIter (B : Set V) : ℕ → Set V
  | 0 => B
  | t + 1 => zfStep G (zfIter B t)

/-- `B` is a standard zero forcing set of `G` if repeated simultaneous rounds
eventually color all vertices blue. -/
def IsZeroForcingSet (B : Set V) : Prop :=
  ∃ t : ℕ, zfIter G B t = Set.univ

/-- `B` is an inclusion-minimal standard zero forcing set of `G`. -/
def IsMinimalZeroForcingSet (B : Set V) : Prop :=
  IsZeroForcingSet G B ∧ ∀ B', B' ⊂ B → ¬ IsZeroForcingSet G B'

/-- The standard propagation time `pt(G, B)` of a zero forcing set `B`. -/
noncomputable def propTime (B : Set V) (h : IsZeroForcingSet G B) : ℕ := by
  classical
  exact Nat.find h

/-- The expanded propagation time set `EPTS(G)`: the set of propagation times
realized by all minimal standard zero forcing sets of `G`. -/
def EPTS : Set ℕ :=
  {t | ∃ (B : Set V) (h : IsZeroForcingSet G B),
    IsMinimalZeroForcingSet G B ∧ propTime G B h = t}

/-- Minimum-cardinality zero forcing sets (for finite graphs). -/
def IsMinimumZeroForcingSet [Fintype V] (B : Finset V) : Prop :=
  IsZeroForcingSet G (B : Set V) ∧
    ∀ B' : Finset V, IsZeroForcingSet G (B' : Set V) → B.card ≤ B'.card

/-- The standard propagation time set `PTS(G)`: the set of propagation times
realized by all minimum-cardinality standard zero forcing sets of `G`. -/
def PTS [Fintype V] : Set ℕ :=
  {t | ∃ (B : Finset V) (h : IsZeroForcingSet G (B : Set V)),
    IsMinimumZeroForcingSet G B ∧ propTime G (B : Set V) h = t}

lemma propTime_eq_one {B : Set V} (h : IsZeroForcingSet G B)
    (hne : B ≠ Set.univ) (hstep : zfStep G B = Set.univ) :
    propTime G B h = 1 := by
  classical
  unfold propTime
  refine (Nat.find_eq_iff h).2 ⟨?_, ?_⟩
  · simpa [zfIter] using hstep
  · intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simpa [zfIter] using hne

lemma zfIter_subset_succ (B : Set V) (t : ℕ) :
    zfIter G B t ⊆ zfIter G B (t + 1) :=
  Set.subset_union_left

/-- `G` is a graph join of two nonempty graphs if its vertex set partitions into
two nonempty parts with all cross edges present. -/
def IsJoin : Prop :=
  ∃ A : Set V, A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ u ∈ A, ∀ v ∈ Aᶜ, G.Adj u v

/-- A graph `G` is a *standard fast join* (Definition 1.5 of arXiv:2511.16335) if
either `G` is complete (`G = ⊤`) or `G` is a join of `t ≥ 2` nonempty subgraphs
(each being an edgeless graph of order `≥ 2` or a disjoint union of two cliques of
orders `≥ 2`). Note in particular that every standard fast join is either complete
or a graph join (`IsJoin G`). -/
def IsStandardFastJoin : Prop :=
  G = ⊤ ∨
    ∃ (ι : Type) (_ : Fintype ι) (f : V → ι),
      2 ≤ Fintype.card ι ∧
      Function.Surjective f ∧
      (∀ u v, f u ≠ f v → G.Adj u v) ∧
      (∀ i : ι,
        let part := {v : V | f v = i}
        ((∃ u ∈ part, ∃ v ∈ part, u ≠ v) ∧ ∀ u ∈ part, ∀ v ∈ part, ¬ G.Adj u v) ∨
        (∃ P Q : Set V,
          P ∪ Q = part ∧ Disjoint P Q ∧
          (∃ u ∈ P, ∃ v ∈ P, u ≠ v) ∧ (∃ u ∈ Q, ∃ v ∈ Q, u ≠ v) ∧
          (∀ u ∈ P, ∀ v ∈ P, u ≠ v → G.Adj u v) ∧
          (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) ∧
          (∀ u ∈ P, ∀ v ∈ Q, ¬ G.Adj u v)))

lemma isJoin_of_isStandardFastJoin_of_ne_top (hfj : IsStandardFastJoin G) (hne : G ≠ ⊤) :
    IsJoin G := by
  rcases hfj with htop | ⟨ι, hfin, f, hcard, hsurj, hcross, _⟩
  · exact absurd htop hne
  · have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne ι
    obtain ⟨u₀, hu₀⟩ := hsurj i₀
    obtain ⟨u₁, hu₁⟩ := hsurj i₁
    refine ⟨{v | f v = i₀}, ⟨u₀, hu₀⟩, ⟨u₁, ?_⟩, ?_⟩
    · show f u₁ ≠ i₀
      rw [hu₁]
      exact hi.symm
    · intro u hu v hv
      apply hcross
      rw [hu]
      exact fun h => hv h.symm

lemma not_isJoin_of_compl_connected (hconn : Gᶜ.Connected) : ¬ IsJoin G := by
  rintro ⟨A, ⟨u, hu⟩, ⟨v, hv⟩, hadj⟩
  have hreach : Gᶜ.Reachable u v := hconn u v
  obtain ⟨w⟩ := hreach
  have hstay : ∀ {x y : V} (p : Gᶜ.Walk x y), x ∈ A → y ∈ A := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x y z hxy p ih =>
      intro hx
      apply ih
      by_contra hy
      have hGadj : G.Adj x y := hadj x hx y hy
      exact hxy.2 hGadj
  exact hv (hstay w hu)

lemma not_isStandardFastJoin_of_ne_top_of_compl_connected
    (hne : G ≠ ⊤) (hconn : Gᶜ.Connected) : ¬ IsStandardFastJoin G :=
  fun hfj => not_isJoin_of_compl_connected G hconn (isJoin_of_isStandardFastJoin_of_ne_top G hfj hne)

end ZeroForcing

/-! ## The crown-graph blow-up family `S_r[a₁K₁, …, aᵣK₁; b₁K₁, …, bᵣK₁]` -/

section CrownBlowup

variable (r : ℕ) (a b : Fin r → ℕ)

/-- Vertices of the independent-set blow-up of the crown graph `S_r = K_{r,r} - M`.
Left fibers are indexed by `i : Fin r` of sizes `a i`; right fibers by `j : Fin r`
of sizes `b j`. -/
abbrev CrownVert : Type :=
  (Σ i : Fin r, Fin (a i)) ⊕ (Σ j : Fin r, Fin (b j))

/-- Adjacency in the blow-up `S_r[a₁K₁, …, aᵣK₁; b₁K₁, …, bᵣK₁]`: a left vertex in
fiber `i` is adjacent to a right vertex in fiber `j` iff `i ≠ j`. -/
def crownAdj : CrownVert r a b → CrownVert r a b → Prop
  | Sum.inl ⟨i, _⟩, Sum.inr ⟨j, _⟩ => i ≠ j
  | Sum.inr ⟨j, _⟩, Sum.inl ⟨i, _⟩ => j ≠ i
  | _, _ => False

/-- The crown-graph blow-up `S_r[a₁K₁, …, aᵣK₁; b₁K₁, …, bᵣK₁]` as a `SimpleGraph`. -/
def crownBlowup : SimpleGraph (CrownVert r a b) where
  Adj := crownAdj r a b
  symm := ⟨by
    rintro (⟨i, x⟩ | ⟨i, x⟩) (⟨j, y⟩ | ⟨j, y⟩) h
    · exact h
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (⟨i, x⟩ | ⟨i, x⟩) h
    · exact h
    · exact h⟩

@[simp] lemma crownBlowup_adj_inl_inl (i₁ i₂ : Fin r) (x₁ : Fin (a i₁)) (x₂ : Fin (a i₂)) :
    ¬ (crownBlowup r a b).Adj (Sum.inl ⟨i₁, x₁⟩) (Sum.inl ⟨i₂, x₂⟩) := by
  simp [crownBlowup, crownAdj]

@[simp] lemma crownBlowup_adj_inr_inr (j₁ j₂ : Fin r) (y₁ : Fin (b j₁)) (y₂ : Fin (b j₂)) :
    ¬ (crownBlowup r a b).Adj (Sum.inr ⟨j₁, y₁⟩) (Sum.inr ⟨j₂, y₂⟩) := by
  simp [crownBlowup, crownAdj]

@[simp] lemma crownBlowup_adj_inl_inr (i j : Fin r) (x : Fin (a i)) (y : Fin (b j)) :
    (crownBlowup r a b).Adj (Sum.inl ⟨i, x⟩) (Sum.inr ⟨j, y⟩) ↔ i ≠ j := Iff.rfl

@[simp] lemma crownBlowup_adj_inr_inl (j i : Fin r) (y : Fin (b j)) (x : Fin (a i)) :
    (crownBlowup r a b).Adj (Sum.inr ⟨j, y⟩) (Sum.inl ⟨i, x⟩) ↔ j ≠ i := Iff.rfl

variable {r a b}

/-- Helper: pick an index in `Fin r` distinct from two given indices (for `r ≥ 3`). -/
lemma exists_ne_two (hr : 3 ≤ r) (i j : Fin r) : ∃ k : Fin r, k ≠ i ∧ k ≠ j := by
  have hcard : ({i, j} : Finset (Fin r)).card ≤ 2 :=
    (Finset.card_insert_le i {j}).trans (by simp)
  have hlt : ({i, j} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

/-- Helper: pick an index in `Fin r` distinct from one given index (for `r ≥ 3`). -/
lemma exists_ne_one (hr : 3 ≤ r) (i : Fin r) : ∃ k : Fin r, k ≠ i := by
  obtain ⟨k, hk, _⟩ := exists_ne_two hr i i
  exact ⟨k, hk⟩

/-- The crown blow-up is connected for `r ≥ 3` and nonempty fibers. -/
theorem crownBlowup_connected (hr : 3 ≤ r)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ j, 1 ≤ b j) :
    (crownBlowup r a b).Connected := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let v₀ : CrownVert r a b := Sum.inl ⟨i₀, ⟨0, ha i₀⟩⟩
  have : Nonempty (CrownVert r a b) := ⟨v₀⟩
  have hreach_v0 : ∀ v : CrownVert r a b, (crownBlowup r a b).Reachable v v₀ := by
    rintro (⟨i, x⟩ | ⟨j, y⟩)
    · obtain ⟨k, hki, hki0⟩ := exists_ne_two hr i i₀
      let w : CrownVert r a b := Sum.inr ⟨k, ⟨0, hb k⟩⟩
      have h1 : (crownBlowup r a b).Adj (Sum.inl ⟨i, x⟩) w := hki.symm
      have h2 : (crownBlowup r a b).Adj w v₀ := hki0
      exact (Adj.reachable h1).trans (Adj.reachable h2)
    · by_cases hj : j = i₀
      · obtain ⟨k, hkj⟩ := exists_ne_one hr j
        obtain ⟨m, hmk, hmi0⟩ := exists_ne_two hr k i₀
        let w1 : CrownVert r a b := Sum.inl ⟨k, ⟨0, ha k⟩⟩
        let w2 : CrownVert r a b := Sum.inr ⟨m, ⟨0, hb m⟩⟩
        have h1 : (crownBlowup r a b).Adj (Sum.inr ⟨j, y⟩) w1 := hkj.symm
        have h2 : (crownBlowup r a b).Adj w1 w2 := hmk.symm
        have h3 : (crownBlowup r a b).Adj w2 v₀ := hmi0
        exact ((Adj.reachable h1).trans (Adj.reachable h2)).trans (Adj.reachable h3)
      · exact Adj.reachable (show (crownBlowup r a b).Adj (Sum.inr ⟨j, y⟩) v₀ from hj)
  refine ⟨fun u v => (hreach_v0 u).trans (hreach_v0 v).symm⟩

/-- The complement of the crown blow-up is connected for `r ≥ 3` and nonempty fibers,
because both sides are cliques in the complement and every matching pair `(inl i, inr i)`
is a cross edge in the complement. -/
theorem crownBlowup_compl_connected (hr : 3 ≤ r)
    (ha : ∀ i, 1 ≤ a i) :
    (crownBlowup r a b)ᶜ.Connected := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let v₀ : CrownVert r a b := Sum.inl ⟨i₀, ⟨0, ha i₀⟩⟩
  have : Nonempty (CrownVert r a b) := ⟨v₀⟩
  have hreach_v0 : ∀ v : CrownVert r a b, (crownBlowup r a b)ᶜ.Reachable v v₀ := by
    rintro (⟨i, x⟩ | ⟨j, y⟩)
    · by_cases h : Sum.inl ⟨i, x⟩ = v₀
      · rw [h]
      · exact Adj.reachable ⟨h, crownBlowup_adj_inl_inl r a b i i₀ x ⟨0, ha i₀⟩⟩
    · let w : CrownVert r a b := Sum.inl ⟨j, ⟨0, ha j⟩⟩
      have h1 : (crownBlowup r a b)ᶜ.Adj (Sum.inr ⟨j, y⟩) w := by
        refine ⟨by simp [w], ?_⟩
        simp [w, crownBlowup, crownAdj]
      have h2 : (crownBlowup r a b)ᶜ.Reachable w v₀ := by
        by_cases h : w = v₀
        · rw [h]
        · exact Adj.reachable ⟨h, crownBlowup_adj_inl_inl r a b j i₀ ⟨0, ha j⟩ ⟨0, ha i₀⟩⟩
      exact (Adj.reachable h1).trans h2
  refine ⟨fun u v => (hreach_v0 u).trans (hreach_v0 v).symm⟩

/-- The crown blow-up is not a complete graph (any two distinct vertices on the left
are non-adjacent). -/
theorem crownBlowup_ne_top (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) :
    crownBlowup r a b ≠ ⊤ := by
  intro htop
  let i₀ : Fin r := ⟨0, by omega⟩
  let u : CrownVert r a b := Sum.inl ⟨i₀, ⟨0, by have := ha i₀; omega⟩⟩
  let v : CrownVert r a b := Sum.inl ⟨i₀, ⟨1, by have := ha i₀; omega⟩⟩
  have huv : u ≠ v := by simp [u, v]
  have hadj : (crownBlowup r a b).Adj u v := by
    rw [htop]
    exact huv
  exact crownBlowup_adj_inl_inl r a b i₀ i₀ _ _ hadj

/-- The crown blow-up is never a standard fast join. -/
theorem crownBlowup_not_standardFastJoin (hr : 3 ≤ r)
    (ha : ∀ i, 2 ≤ a i) :
    ¬ IsStandardFastJoin (crownBlowup r a b) :=
  not_isStandardFastJoin_of_ne_top_of_compl_connected (crownBlowup r a b)
    (crownBlowup_ne_top hr ha)
    (crownBlowup_compl_connected hr (fun i => by have := ha i; omega))

/-! ### Obstructions to zero forcing in `crownBlowup` -/

/-- General twin obstruction: if `w₁ ≠ w₂` are false twins (same open neighborhood)
both outside `B`, neither can ever be forced. -/
lemma not_zf_of_false_twins {V : Type*} (G : SimpleGraph V) (B : Set V)
    {w₁ w₂ : V} (hne : w₁ ≠ w₂) (htwin : ∀ u, G.Adj u w₁ ↔ G.Adj u w₂)
    (hw₁ : w₁ ∉ B) (hw₂ : w₂ ∉ B) : ¬ IsZeroForcingSet G B := by
  have hstay : ∀ t, w₁ ∉ zfIter G B t ∧ w₂ ∉ zfIter G B t := by
    intro t
    induction t with
    | zero => exact ⟨hw₁, hw₂⟩
    | succ t ih =>
      rcases ih with ⟨h1, h2⟩
      constructor
      · rintro (hm | ⟨u, _, _, huw1, huniq⟩)
        · exact h1 hm
        · exact hne.symm (huniq w₂ ((htwin u).mp huw1) h2)
      · rintro (hm | ⟨u, _, _, huw2, huniq⟩)
        · exact h2 hm
        · exact hne (huniq w₁ ((htwin u).mpr huw2) h1)
  rintro ⟨t, ht⟩
  have hmem : w₁ ∈ zfIter G B t := by rw [ht]; trivial
  exact (hstay t).1 hmem

/-- Every zero forcing set of `crownBlowup` leaves at most one white vertex in each left fiber. -/
lemma left_fiber_unique_white {B : Set (CrownVert r a b)}
    (hzf : IsZeroForcingSet (crownBlowup r a b) B)
    (i : Fin r) {x₁ x₂ : Fin (a i)}
    (hx₁ : Sum.inl ⟨i, x₁⟩ ∉ B) (hx₂ : Sum.inl ⟨i, x₂⟩ ∉ B) : x₁ = x₂ := by
  by_contra hne
  have hvne : (Sum.inl ⟨i, x₁⟩ : CrownVert r a b) ≠ Sum.inl ⟨i, x₂⟩ := by
    intro h; exact hne (by simpa using h)
  have htwin : ∀ u, (crownBlowup r a b).Adj u (Sum.inl ⟨i, x₁⟩) ↔
      (crownBlowup r a b).Adj u (Sum.inl ⟨i, x₂⟩) := by
    rintro (⟨_, _⟩ | ⟨_, _⟩) <;> simp [crownBlowup, crownAdj]
  exact not_zf_of_false_twins (crownBlowup r a b) B hvne htwin hx₁ hx₂ hzf

/-- Every zero forcing set of `crownBlowup` leaves at most one white vertex in each right fiber. -/
lemma right_fiber_unique_white {B : Set (CrownVert r a b)}
    (hzf : IsZeroForcingSet (crownBlowup r a b) B)
    (j : Fin r) {y₁ y₂ : Fin (b j)}
    (hy₁ : Sum.inr ⟨j, y₁⟩ ∉ B) (hy₂ : Sum.inr ⟨j, y₂⟩ ∉ B) : y₁ = y₂ := by
  by_contra hne
  have hvne : (Sum.inr ⟨j, y₁⟩ : CrownVert r a b) ≠ Sum.inr ⟨j, y₂⟩ := by
    intro h; exact hne (by simpa using h)
  have htwin : ∀ u, (crownBlowup r a b).Adj u (Sum.inr ⟨j, y₁⟩) ↔
      (crownBlowup r a b).Adj u (Sum.inr ⟨j, y₂⟩) := by
    rintro (⟨_, _⟩ | ⟨_, _⟩) <;> simp [crownBlowup, crownAdj]
  exact not_zf_of_false_twins (crownBlowup r a b) B hvne htwin hy₁ hy₂ hzf

/-- If three distinct left fibers each contain a white vertex outside `B`, none of
those three vertices can ever be forced. -/
lemma not_zf_of_three_left_white (B : Set (CrownVert r a b))
    {i₁ i₂ i₃ : Fin r} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {x₁ : Fin (a i₁)} {x₂ : Fin (a i₂)} {x₃ : Fin (a i₃)}
    (hw₁ : Sum.inl ⟨i₁, x₁⟩ ∉ B) (hw₂ : Sum.inl ⟨i₂, x₂⟩ ∉ B) (hw₃ : Sum.inl ⟨i₃, x₃⟩ ∉ B) :
    ¬ IsZeroForcingSet (crownBlowup r a b) B := by
  let w₁ : CrownVert r a b := Sum.inl ⟨i₁, x₁⟩
  let w₂ : CrownVert r a b := Sum.inl ⟨i₂, x₂⟩
  let w₃ : CrownVert r a b := Sum.inl ⟨i₃, x₃⟩
  have hblock : ∀ (S : Set (CrownVert r a b))
      (k₁ k₂ k₃ : Fin r) (_ : k₁ ≠ k₂) (_ : k₁ ≠ k₃) (_ : k₂ ≠ k₃)
      (z₁ : Fin (a k₁)) (z₂ : Fin (a k₂)) (z₃ : Fin (a k₃)),
      Sum.inl ⟨k₁, z₁⟩ ∉ S → Sum.inl ⟨k₂, z₂⟩ ∉ S → Sum.inl ⟨k₃, z₃⟩ ∉ S →
      Sum.inl ⟨k₁, z₁⟩ ∉ zfStep (crownBlowup r a b) S := by
    intro S k₁ k₂ k₃ hk12 hk13 hk23 z₁ z₂ z₃ h1 h2 h3
    rintro (hm | ⟨u, _, _, huw, huniq⟩)
    · exact h1 hm
    · cases u with
      | inl p => exact crownBlowup_adj_inl_inl r a b p.1 k₁ p.2 z₁ huw
      | inr q =>
        by_cases hqk2 : q.1 = k₂
        · have hqk3 : q.1 ≠ k₃ := by rw [hqk2]; exact hk23
          have heq := huniq (Sum.inl ⟨k₃, z₃⟩) hqk3 h3
          have : k₃ = k₁ := by
            injection heq with hsig
            exact congrArg Sigma.fst hsig
          exact hk13 this.symm
        · have heq := huniq (Sum.inl ⟨k₂, z₂⟩) hqk2 h2
          have : k₂ = k₁ := by
            injection heq with hsig
            exact congrArg Sigma.fst hsig
          exact hk12 this.symm
  have hstay : ∀ t, w₁ ∉ zfIter (crownBlowup r a b) B t ∧
      w₂ ∉ zfIter (crownBlowup r a b) B t ∧ w₃ ∉ zfIter (crownBlowup r a b) B t := by
    intro t
    induction t with
    | zero => exact ⟨hw₁, hw₂, hw₃⟩
    | succ t ih =>
      rcases ih with ⟨h1, h2, h3⟩
      exact ⟨hblock _ i₁ i₂ i₃ h12 h13 h23 x₁ x₂ x₃ h1 h2 h3,
             hblock _ i₂ i₁ i₃ h12.symm h23 h13 x₂ x₁ x₃ h2 h1 h3,
             hblock _ i₃ i₁ i₂ h13.symm h23.symm h12 x₃ x₁ x₂ h3 h1 h2⟩
  rintro ⟨t, ht⟩
  have hmem : w₁ ∈ zfIter (crownBlowup r a b) B t := by rw [ht]; trivial
  exact (hstay t).1 hmem

/-- Symmetric obstruction on the right side: three distinct right fibers with white
vertices prevent zero forcing. -/
lemma not_zf_of_three_right_white (B : Set (CrownVert r a b))
    {j₁ j₂ j₃ : Fin r} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    {y₁ : Fin (b j₁)} {y₂ : Fin (b j₂)} {y₃ : Fin (b j₃)}
    (hw₁ : Sum.inr ⟨j₁, y₁⟩ ∉ B) (hw₂ : Sum.inr ⟨j₂, y₂⟩ ∉ B) (hw₃ : Sum.inr ⟨j₃, y₃⟩ ∉ B) :
    ¬ IsZeroForcingSet (crownBlowup r a b) B := by
  let w₁ : CrownVert r a b := Sum.inr ⟨j₁, y₁⟩
  let w₂ : CrownVert r a b := Sum.inr ⟨j₂, y₂⟩
  let w₃ : CrownVert r a b := Sum.inr ⟨j₃, y₃⟩
  have hblock : ∀ (S : Set (CrownVert r a b))
      (k₁ k₂ k₃ : Fin r) (_ : k₁ ≠ k₂) (_ : k₁ ≠ k₃) (_ : k₂ ≠ k₃)
      (z₁ : Fin (b k₁)) (z₂ : Fin (b k₂)) (z₃ : Fin (b k₃)),
      Sum.inr ⟨k₁, z₁⟩ ∉ S → Sum.inr ⟨k₂, z₂⟩ ∉ S → Sum.inr ⟨k₃, z₃⟩ ∉ S →
      Sum.inr ⟨k₁, z₁⟩ ∉ zfStep (crownBlowup r a b) S := by
    intro S k₁ k₂ k₃ hk12 hk13 hk23 z₁ z₂ z₃ h1 h2 h3
    rintro (hm | ⟨u, _, _, huw, huniq⟩)
    · exact h1 hm
    · cases u with
      | inr q => exact crownBlowup_adj_inr_inr r a b q.1 k₁ q.2 z₁ huw
      | inl p =>
        by_cases hpk2 : p.1 = k₂
        · have hpk3 : p.1 ≠ k₃ := by rw [hpk2]; exact hk23
          have heq := huniq (Sum.inr ⟨k₃, z₃⟩) hpk3 h3
          have : k₃ = k₁ := by
            injection heq with hsig
            exact congrArg Sigma.fst hsig
          exact hk13 this.symm
        · have heq := huniq (Sum.inr ⟨k₂, z₂⟩) hpk2 h2
          have : k₂ = k₁ := by
            injection heq with hsig
            exact congrArg Sigma.fst hsig
          exact hk12 this.symm
  have hstay : ∀ t, w₁ ∉ zfIter (crownBlowup r a b) B t ∧
      w₂ ∉ zfIter (crownBlowup r a b) B t ∧ w₃ ∉ zfIter (crownBlowup r a b) B t := by
    intro t
    induction t with
    | zero => exact ⟨hw₁, hw₂, hw₃⟩
    | succ t ih =>
      rcases ih with ⟨h1, h2, h3⟩
      exact ⟨hblock _ j₁ j₂ j₃ h12 h13 h23 y₁ y₂ y₃ h1 h2 h3,
             hblock _ j₂ j₁ j₃ h12.symm h23 h13 y₂ y₁ y₃ h2 h1 h3,
             hblock _ j₃ j₁ j₂ h13.symm h23.symm h12 y₃ y₁ y₂ h3 h1 h2⟩
  rintro ⟨t, ht⟩
  have hmem : w₁ ∈ zfIter (crownBlowup r a b) B t := by rw [ht]; trivial
  exact (hstay t).1 hmem

/-! ### Exact characterization and one-round forcing -/

/-- The finite set of left fiber indices that contain at least one white vertex. -/
noncomputable def leftWhiteFibers (B : Set (CrownVert r a b)) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun i => ∃ x : Fin (a i), Sum.inl ⟨i, x⟩ ∉ B)

/-- The finite set of right fiber indices that contain at least one white vertex. -/
noncomputable def rightWhiteFibers (B : Set (CrownVert r a b)) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun j => ∃ y : Fin (b j), Sum.inr ⟨j, y⟩ ∉ B)

lemma card_leftWhiteFibers_le_two {B : Set (CrownVert r a b)}
    (hzf : IsZeroForcingSet (crownBlowup r a b) B) :
    (leftWhiteFibers B).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (leftWhiteFibers B).card := by omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hs_card
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := hs_card
  have hmem1 : i₁ ∈ leftWhiteFibers B := hs_sub (by simp)
  have hmem2 : i₂ ∈ leftWhiteFibers B := hs_sub (by simp)
  have hmem3 : i₃ ∈ leftWhiteFibers B := hs_sub (by simp)
  simp only [leftWhiteFibers, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2 hmem3
  obtain ⟨x₁, hx₁⟩ := hmem1
  obtain ⟨x₂, hx₂⟩ := hmem2
  obtain ⟨x₃, hx₃⟩ := hmem3
  exact not_zf_of_three_left_white B h12 h13 h23 hx₁ hx₂ hx₃ hzf

lemma card_rightWhiteFibers_le_two {B : Set (CrownVert r a b)}
    (hzf : IsZeroForcingSet (crownBlowup r a b) B) :
    (rightWhiteFibers B).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (rightWhiteFibers B).card := by omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hs_card
  obtain ⟨j₁, j₂, j₃, h12, h13, h23, rfl⟩ := hs_card
  have hmem1 : j₁ ∈ rightWhiteFibers B := hs_sub (by simp)
  have hmem2 : j₂ ∈ rightWhiteFibers B := hs_sub (by simp)
  have hmem3 : j₃ ∈ rightWhiteFibers B := hs_sub (by simp)
  simp only [rightWhiteFibers, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2 hmem3
  obtain ⟨y₁, hy₁⟩ := hmem1
  obtain ⟨y₂, hy₂⟩ := hmem2
  obtain ⟨y₃, hy₃⟩ := hmem3
  exact not_zf_of_three_right_white B h12 h13 h23 hy₁ hy₂ hy₃ hzf

/-- Structural condition characterizing zero forcing sets of `crownBlowup r a b`. -/
def GoodSet (B : Set (CrownVert r a b)) : Prop :=
  (∀ i (x₁ x₂ : Fin (a i)), Sum.inl ⟨i, x₁⟩ ∉ B → Sum.inl ⟨i, x₂⟩ ∉ B → x₁ = x₂) ∧
  (∀ j (y₁ y₂ : Fin (b j)), Sum.inr ⟨j, y₁⟩ ∉ B → Sum.inr ⟨j, y₂⟩ ∉ B → y₁ = y₂) ∧
  (leftWhiteFibers B).card ≤ 2 ∧
  (rightWhiteFibers B).card ≤ 2

/-- Every `GoodSet` forces the entire graph in at most ONE round! -/
theorem zfStep_eq_univ_of_goodSet (hr : 3 ≤ r)
    (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j)
    {B : Set (CrownVert r a b)} (hgood : GoodSet B) :
    zfStep (crownBlowup r a b) B = Set.univ := by
  rcases hgood with ⟨hLuniq, hRuniq, hLcard, hRcard⟩
  ext w
  simp only [Set.mem_univ, iff_true]
  by_cases hw : w ∈ B
  · exact Or.inl hw
  · right
    cases w with
    | inl p =>
      rcases p with ⟨i, x⟩
      have hi_mem : i ∈ leftWhiteFibers B := by
        simp [leftWhiteFibers]
        exact ⟨x, hw⟩
      -- Choose a right fiber index `k ≠ i` such that all other left white fibers equal `k`
      have hk_ex : ∃ k : Fin r, k ≠ i ∧ ∀ i' ∈ leftWhiteFibers B, i' ≠ k → i' = i := by
        by_cases hsub : ∃ k ∈ leftWhiteFibers B, k ≠ i
        · obtain ⟨k, hk_mem, hki⟩ := hsub
          refine ⟨k, hki, fun i' hi' hik => ?_⟩
          by_contra hii'
          have h3 : ({i, k, i'} : Finset (Fin r)) ⊆ leftWhiteFibers B := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard3 : ({i, k, i'} : Finset (Fin r)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hik]
            · simp [Ne.symm hki, Ne.symm hii']
          have := Finset.card_le_card h3
          omega
        · push Not at hsub
          obtain ⟨k, hki⟩ := exists_ne_one hr i
          exact ⟨k, hki, fun i' hi' _ => hsub i' hi'⟩
      obtain ⟨k, hki, hother⟩ := hk_ex
      -- Pick a blue vertex in right fiber `k` (exists since `b k ≥ 2` and at most one is white)
      have hy_ex : ∃ y : Fin (b k), Sum.inr ⟨k, y⟩ ∈ B := by
        let y0 : Fin (b k) := ⟨0, by have := hb k; omega⟩
        let y1 : Fin (b k) := ⟨1, by have := hb k; omega⟩
        by_cases h0 : Sum.inr ⟨k, y0⟩ ∈ B
        · exact ⟨y0, h0⟩
        · by_cases h1 : Sum.inr ⟨k, y1⟩ ∈ B
          · exact ⟨y1, h1⟩
          · exfalso
            have := hRuniq k y0 y1 h0 h1
            simp [y0, y1] at this
      obtain ⟨y, hyB⟩ := hy_ex
      refine ⟨Sum.inr ⟨k, y⟩, hyB, hw, hki, ?_⟩
      intro v hadj hv
      cases v with
      | inr q => exact absurd hadj (crownBlowup_adj_inr_inr r a b k q.1 y q.2)
      | inl p' =>
        rcases p' with ⟨i', x'⟩
        have hki' : k ≠ i' := hadj
        have hi'_mem : i' ∈ leftWhiteFibers B := by
          simp [leftWhiteFibers]
          exact ⟨x', hv⟩
        have hi'_eq : i' = i := hother i' hi'_mem hki'.symm
        subst hi'_eq
        have hx'_eq : x' = x := hLuniq i' x' x hv hw
        subst hx'_eq
        rfl
    | inr q =>
      rcases q with ⟨j, y⟩
      have hj_mem : j ∈ rightWhiteFibers B := by
        simp [rightWhiteFibers]
        exact ⟨y, hw⟩
      have hk_ex : ∃ k : Fin r, k ≠ j ∧ ∀ j' ∈ rightWhiteFibers B, j' ≠ k → j' = j := by
        by_cases hsub : ∃ k ∈ rightWhiteFibers B, k ≠ j
        · obtain ⟨k, hk_mem, hkj⟩ := hsub
          refine ⟨k, hkj, fun j' hj' hjk => ?_⟩
          by_contra hjj'
          have h3 : ({j, k, j'} : Finset (Fin r)) ⊆ rightWhiteFibers B := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hcard3 : ({j, k, j'} : Finset (Fin r)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hjk]
            · simp [Ne.symm hkj, Ne.symm hjj']
          have := Finset.card_le_card h3
          omega
        · push Not at hsub
          obtain ⟨k, hkj⟩ := exists_ne_one hr j
          exact ⟨k, hkj, fun j' hj' _ => hsub j' hj'⟩
      obtain ⟨k, hkj, hother⟩ := hk_ex
      have hx_ex : ∃ x : Fin (a k), Sum.inl ⟨k, x⟩ ∈ B := by
        let x0 : Fin (a k) := ⟨0, by have := ha k; omega⟩
        let x1 : Fin (a k) := ⟨1, by have := ha k; omega⟩
        by_cases h0 : Sum.inl ⟨k, x0⟩ ∈ B
        · exact ⟨x0, h0⟩
        · by_cases h1 : Sum.inl ⟨k, x1⟩ ∈ B
          · exact ⟨x1, h1⟩
          · exfalso
            have := hLuniq k x0 x1 h0 h1
            simp [x0, x1] at this
      obtain ⟨x, hxB⟩ := hx_ex
      refine ⟨Sum.inl ⟨k, x⟩, hxB, hw, hkj, ?_⟩
      intro v hadj hv
      cases v with
      | inl p => exact absurd hadj (crownBlowup_adj_inl_inl r a b k p.1 x p.2)
      | inr q' =>
        rcases q' with ⟨j', y'⟩
        have hkj' : k ≠ j' := hadj
        have hj'_mem : j' ∈ rightWhiteFibers B := by
          simp [rightWhiteFibers]
          exact ⟨y', hv⟩
        have hj'_eq : j' = j := hother j' hj'_mem hkj'.symm
        subst hj'_eq
        have hy'_eq : y' = y := hRuniq j' y' y hv hw
        subst hy'_eq
        rfl

/-- Exact characterization of zero forcing sets of `crownBlowup r a b`. -/
theorem crownBlowup_isZF_iff (hr : 3 ≤ r)
    (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j)
    (B : Set (CrownVert r a b)) :
    IsZeroForcingSet (crownBlowup r a b) B ↔ GoodSet B := by
  constructor
  · intro hzf
    exact ⟨fun i _ _ h1 h2 => left_fiber_unique_white hzf i h1 h2,
           fun j _ _ h1 h2 => right_fiber_unique_white hzf j h1 h2,
           card_leftWhiteFibers_le_two hzf,
           card_rightWhiteFibers_le_two hzf⟩
  · intro hgood
    exact ⟨1, by simpa [zfIter] using zfStep_eq_univ_of_goodSet hr ha hb hgood⟩

/-- **Key theorem:** Every proper zero forcing set of `crownBlowup r a b` has
standard propagation time **exactly 1**. -/
theorem crownBlowup_propTime_eq_one (hr : 3 ≤ r)
    (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j)
    {B : Set (CrownVert r a b)} (hzf : IsZeroForcingSet (crownBlowup r a b) B)
    (hne : B ≠ Set.univ) :
    propTime (crownBlowup r a b) B hzf = 1 :=
  propTime_eq_one (crownBlowup r a b) hzf hne
    (zfStep_eq_univ_of_goodSet hr ha hb ((crownBlowup_isZF_iff hr ha hb B).mp hzf))

/-- Every zero forcing set of `crownBlowup r a b` has at most 4 white vertices,
hence cardinality at least `|V| - 4`. -/
lemma crownBlowup_white_card_le_four {B : Finset (CrownVert r a b)}
    (hzf : IsZeroForcingSet (crownBlowup r a b) (B : Set (CrownVert r a b))) :
    Bᶜ.card ≤ 4 := by
  classical
  have hLuniq := fun i x₁ x₂ => left_fiber_unique_white hzf i (x₁ := x₁) (x₂ := x₂)
  have hRuniq := fun j y₁ y₂ => right_fiber_unique_white hzf j (y₁ := y₁) (y₂ := y₂)
  have hLcard := card_leftWhiteFibers_le_two hzf
  have hRcard := card_rightWhiteFibers_le_two hzf
  -- Map each white vertex to its fiber index `Sum.inl i` or `Sum.inr j`
  let proj : CrownVert r a b → Fin r ⊕ Fin r
    | Sum.inl p => Sum.inl p.1
    | Sum.inr q => Sum.inr q.1
  have hinj : Set.InjOn proj ((Bᶜ : Finset (CrownVert r a b)) : Set (CrownVert r a b)) := by
    intro u hu v hv heq
    simp only [Finset.mem_coe, Finset.mem_compl] at hu hv
    cases u with
    | inl p =>
      cases v with
      | inr q => simp [proj] at heq
      | inl p' =>
        simp only [proj, Sum.inl.injEq] at heq
        rcases p with ⟨i, x⟩
        rcases p' with ⟨i', x'⟩
        simp only at heq
        subst heq
        have hx : x = x' := hLuniq i x x' (by simpa using hu) (by simpa using hv)
        subst hx
        rfl
    | inr q =>
      cases v with
      | inl p => simp [proj] at heq
      | inr q' =>
        simp only [proj, Sum.inr.injEq] at heq
        rcases q with ⟨j, y⟩
        rcases q' with ⟨j', y'⟩
        simp only at heq
        subst heq
        have hy : y = y' := hRuniq j y y' (by simpa using hu) (by simpa using hv)
        subst hy
        rfl
  have hsub : Bᶜ.image proj ⊆
      (leftWhiteFibers (B : Set (CrownVert r a b))).image Sum.inl ∪
      (rightWhiteFibers (B : Set (CrownVert r a b))).image Sum.inr := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
    simp only [Finset.mem_compl] at hv
    cases v with
    | inl p =>
      apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨p.1, ?_, rfl⟩
      simp only [leftWhiteFibers, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p.2, by simpa using hv⟩
    | inr q =>
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨q.1, ?_, rfl⟩
      simp only [rightWhiteFibers, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q.2, by simpa using hv⟩
  calc Bᶜ.card
      = (Bᶜ.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((leftWhiteFibers (B : Set (CrownVert r a b))).image Sum.inl ∪
         (rightWhiteFibers (B : Set (CrownVert r a b))).image Sum.inr).card :=
          Finset.card_le_card hsub
    _ ≤ ((leftWhiteFibers (B : Set (CrownVert r a b))).image Sum.inl).card +
        ((rightWhiteFibers (B : Set (CrownVert r a b))).image Sum.inr).card :=
          Finset.card_union_le _ _
    _ ≤ (leftWhiteFibers (B : Set (CrownVert r a b))).card +
        (rightWhiteFibers (B : Set (CrownVert r a b))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2 + 2 := Nat.add_le_add hLcard hRcard
    _ = 4 := rfl

/-- Explicit minimum (and minimal) zero forcing set of `crownBlowup r a b` of size
`|V| - 4`, obtained by leaving one white vertex in each of left fibers `0, 1` and
right fibers `0, 1`. -/
def witnessZF (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j) :
    Finset (CrownVert r a b) :=
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let wL0 : CrownVert r a b := Sum.inl ⟨i0, ⟨0, by have := ha i0; omega⟩⟩
  let wL1 : CrownVert r a b := Sum.inl ⟨i1, ⟨0, by have := ha i1; omega⟩⟩
  let wR0 : CrownVert r a b := Sum.inr ⟨i0, ⟨0, by have := hb i0; omega⟩⟩
  let wR1 : CrownVert r a b := Sum.inr ⟨i1, ⟨0, by have := hb i1; omega⟩⟩
  ({wL0, wL1, wR0, wR1} : Finset (CrownVert r a b))ᶜ

lemma witnessZF_compl_card (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j) :
    (witnessZF hr ha hb)ᶜ.card = 4 := by
  classical
  unfold witnessZF
  rw [compl_compl]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp

lemma witnessZF_isZF (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j) :
    IsZeroForcingSet (crownBlowup r a b) (witnessZF hr ha hb : Set (CrownVert r a b)) := by
  rw [crownBlowup_isZF_iff hr ha hb]
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hmem : ∀ v : CrownVert r a b,
      v ∉ (witnessZF hr ha hb : Set (CrownVert r a b)) ↔
        v = Sum.inl ⟨i0, ⟨0, by have := ha i0; omega⟩⟩ ∨
        v = Sum.inl ⟨i1, ⟨0, by have := ha i1; omega⟩⟩ ∨
        v = Sum.inr ⟨i0, ⟨0, by have := hb i0; omega⟩⟩ ∨
        v = Sum.inr ⟨i1, ⟨0, by have := hb i1; omega⟩⟩ := by
    intro v
    simp only [witnessZF, Finset.mem_coe, Finset.mem_compl, not_not, Finset.mem_insert,
      Finset.mem_singleton, i0, i1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x₁ x₂ h1 h2
    rw [hmem] at h1 h2
    have hval : ∀ {x : Fin (a i)},
        (Sum.inl ⟨i, x⟩ : CrownVert r a b) = Sum.inl ⟨i0, ⟨0, by have := ha i0; omega⟩⟩ ∨
        (Sum.inl ⟨i, x⟩ : CrownVert r a b) = Sum.inl ⟨i1, ⟨0, by have := ha i1; omega⟩⟩ ∨
        (Sum.inl ⟨i, x⟩ : CrownVert r a b) = Sum.inr ⟨i0, ⟨0, by have := hb i0; omega⟩⟩ ∨
        (Sum.inl ⟨i, x⟩ : CrownVert r a b) = Sum.inr ⟨i1, ⟨0, by have := hb i1; omega⟩⟩ →
        x.1 = 0 := by
      intro x hx
      rcases hx with h | h | h | h
      · have hs : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) = ⟨i0, ⟨0, by have := ha i0; omega⟩⟩ :=
          Sum.inl.inj h
        exact congrArg (fun p : Σ k : Fin r, Fin (a k) => p.2.1) hs
      · have hs : (⟨i, x⟩ : Σ k : Fin r, Fin (a k)) = ⟨i1, ⟨0, by have := ha i1; omega⟩⟩ :=
          Sum.inl.inj h
        exact congrArg (fun p : Σ k : Fin r, Fin (a k) => p.2.1) hs
      · cases h
      · cases h
    exact Fin.ext ((hval h1).trans (hval h2).symm)
  · intro j y₁ y₂ h1 h2
    rw [hmem] at h1 h2
    have hval : ∀ {y : Fin (b j)},
        (Sum.inr ⟨j, y⟩ : CrownVert r a b) = Sum.inl ⟨i0, ⟨0, by have := ha i0; omega⟩⟩ ∨
        (Sum.inr ⟨j, y⟩ : CrownVert r a b) = Sum.inl ⟨i1, ⟨0, by have := ha i1; omega⟩⟩ ∨
        (Sum.inr ⟨j, y⟩ : CrownVert r a b) = Sum.inr ⟨i0, ⟨0, by have := hb i0; omega⟩⟩ ∨
        (Sum.inr ⟨j, y⟩ : CrownVert r a b) = Sum.inr ⟨i1, ⟨0, by have := hb i1; omega⟩⟩ →
        y.1 = 0 := by
      intro y hy
      rcases hy with h | h | h | h
      · cases h
      · cases h
      · have hs : (⟨j, y⟩ : Σ k : Fin r, Fin (b k)) = ⟨i0, ⟨0, by have := hb i0; omega⟩⟩ :=
          Sum.inr.inj h
        exact congrArg (fun p : Σ k : Fin r, Fin (b k) => p.2.1) hs
      · have hs : (⟨j, y⟩ : Σ k : Fin r, Fin (b k)) = ⟨i1, ⟨0, by have := hb i1; omega⟩⟩ :=
          Sum.inr.inj h
        exact congrArg (fun p : Σ k : Fin r, Fin (b k) => p.2.1) hs
    exact Fin.ext ((hval h1).trans (hval h2).symm)
  · have hsub : leftWhiteFibers (witnessZF hr ha hb : Set (CrownVert r a b)) ⊆ {i0, i1} := by
      intro i hi
      simp only [leftWhiteFibers, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨x, hx⟩ := hi
      rw [hmem] at hx
      rcases hx with h | h | h | h
      · have hi0 : i = i0 := by
          injection h with hsig
          exact congrArg Sigma.fst hsig
        simp [hi0]
      · have hi1 : i = i1 := by
          injection h with hsig
          exact congrArg Sigma.fst hsig
        simp [hi1]
      · simp at h
      · simp at h
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  · have hsub : rightWhiteFibers (witnessZF hr ha hb : Set (CrownVert r a b)) ⊆ {i0, i1} := by
      intro j hj
      simp only [rightWhiteFibers, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨y, hy⟩ := hj
      rw [hmem] at hy
      rcases hy with h | h | h | h
      · simp at h
      · simp at h
      · have hj0 : j = i0 := by
          injection h with hsig
          exact congrArg Sigma.fst hsig
        simp [hj0]
      · have hj1 : j = i1 := by
          injection h with hsig
          exact congrArg Sigma.fst hsig
        simp [hj1]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

lemma witnessZF_isMinimum (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j) :
    IsMinimumZeroForcingSet (crownBlowup r a b) (witnessZF hr ha hb) := by
  refine ⟨witnessZF_isZF hr ha hb, fun B' hB' => ?_⟩
  have h1 := crownBlowup_white_card_le_four hB'
  have h2 := witnessZF_compl_card hr ha hb
  have hc1 := Finset.card_add_card_compl (witnessZF hr ha hb)
  have hc2 := Finset.card_add_card_compl B'
  omega

lemma witnessZF_isMinimal (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j) :
    IsMinimalZeroForcingSet (crownBlowup r a b) (witnessZF hr ha hb : Set (CrownVert r a b)) := by
  classical
  refine ⟨witnessZF_isZF hr ha hb, fun B' hss hzf' => ?_⟩
  let Bf : Finset (CrownVert r a b) := B'.toFinset
  have hBf_coe : (Bf : Set (CrownVert r a b)) = B' := Set.coe_toFinset B'
  have hlt : Bf ⊂ witnessZF hr ha hb := by
    rw [← Finset.coe_ssubset, hBf_coe]
    exact hss
  have hcard_lt : Bf.card < (witnessZF hr ha hb).card := Finset.card_lt_card hlt
  have hmin := (witnessZF_isMinimum hr ha hb).2 Bf (by rwa [hBf_coe])
  omega

lemma witnessZF_ne_univ (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j) :
    (witnessZF hr ha hb : Set (CrownVert r a b)) ≠ Set.univ := by
  intro heq
  have hfc : witnessZF hr ha hb = Finset.univ := by
    ext v
    have hv : v ∈ (witnessZF hr ha hb : Set (CrownVert r a b)) := by rw [heq]; trivial
    simpa using hv
  have hcomp : (witnessZF hr ha hb)ᶜ = ∅ := by rw [hfc, Finset.compl_univ]
  have h4 := witnessZF_compl_card hr ha hb
  rw [hcomp, Finset.card_empty] at h4
  omega

/-- The expanded propagation time set `EPTS` of `crownBlowup r a b` is `{1}`. -/
theorem crownBlowup_EPTS (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j) :
    EPTS (crownBlowup r a b) = {1} := by
  ext t
  simp only [EPTS, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨B, hzf, hmin, rfl⟩
    have hne : B ≠ Set.univ := by
      intro huniv
      subst huniv
      have hss : (witnessZF hr ha hb : Set (CrownVert r a b)) ⊂ Set.univ :=
        Set.ssubset_univ_iff.mpr (witnessZF_ne_univ hr ha hb)
      exact hmin.2 _ hss (witnessZF_isZF hr ha hb)
    exact crownBlowup_propTime_eq_one hr ha hb hzf hne
  · rintro rfl
    exact ⟨(witnessZF hr ha hb : Set (CrownVert r a b)),
           witnessZF_isZF hr ha hb,
           witnessZF_isMinimal hr ha hb,
           crownBlowup_propTime_eq_one hr ha hb (witnessZF_isZF hr ha hb)
             (witnessZF_ne_univ hr ha hb)⟩

/-- The standard propagation time set `PTS` (over minimum zero forcing sets) of
`crownBlowup r a b` is also `{1}`. -/
theorem crownBlowup_PTS (hr : 3 ≤ r) (ha : ∀ i, 2 ≤ a i) (hb : ∀ j, 2 ≤ b j) :
    PTS (crownBlowup r a b) = {1} := by
  ext t
  simp only [PTS, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨B, hzf, hmin, rfl⟩
    have hne : (B : Set (CrownVert r a b)) ≠ Set.univ := by
      intro huniv
      have hBc : B = Finset.univ := by
        ext v
        have hv : v ∈ (B : Set (CrownVert r a b)) := by rw [huniv]; trivial
        simpa using hv
      have hle := hmin.2 (witnessZF hr ha hb) (witnessZF_isZF hr ha hb)
      have hcard_u : B.card = Fintype.card (CrownVert r a b) := by rw [hBc, Finset.card_univ]
      have hcomp := Finset.card_add_card_compl (witnessZF hr ha hb)
      have h4 := witnessZF_compl_card hr ha hb
      omega
    exact crownBlowup_propTime_eq_one hr ha hb hzf hne
  · rintro rfl
    exact ⟨witnessZF hr ha hb,
           witnessZF_isZF hr ha hb,
           witnessZF_isMinimum hr ha hb,
           crownBlowup_propTime_eq_one hr ha hb (witnessZF_isZF hr ha hb)
             (witnessZF_ne_univ hr ha hb)⟩

end CrownBlowup

/-! ## Explicit 12-vertex counterexample and disproof of Conjecture 1.8 -/

/-- The smallest counterexample `C₆[2K₁] = S₃[2K₁, 2K₁, 2K₁; 2K₁, 2K₁, 2K₁]` on 12 vertices. -/
abbrev C6BlowupVert : Type := CrownVert 3 (fun _ => 2) (fun _ => 2)

/-- The 12-vertex 4-regular counterexample graph `C₆[2K₁]`. -/
def C6Blowup : SimpleGraph C6BlowupVert := crownBlowup 3 (fun _ => 2) (fun _ => 2)

theorem C6Blowup_card : Fintype.card C6BlowupVert = 12 := by
  simp [C6BlowupVert, CrownVert]

/-- **Main Theorem 1 (Disproof of Conjecture 1.8 of Ferrero–Hall–Hogben–Hunnell–Small,
arXiv:2511.16335):** Not every connected graph with fixed standard zero forcing
propagation time 1 (`EPTS(G) = {1}`, `PTS(G) = {1}`, and every proper zero forcing
set forces in 1 round) is a standard fast join. -/
theorem disproof_conjecture_1_8 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected →
      EPTS G = {1} →
      PTS G = {1} →
      (∀ B (h : IsZeroForcingSet G B), B ≠ Set.univ → propTime G B h = 1) →
      IsStandardFastJoin G := by
  intro hall
  have hfj := hall C6BlowupVert C6Blowup
    (crownBlowup_connected (by omega) (fun _ => by omega) (fun _ => by omega))
    (crownBlowup_EPTS (by omega) (fun _ => by omega) (fun _ => by omega))
    (crownBlowup_PTS (by omega) (fun _ => by omega) (fun _ => by omega))
    (fun B h hne => crownBlowup_propTime_eq_one (by omega) (fun _ => by omega)
      (fun _ => by omega) h hne)
  exact crownBlowup_not_standardFastJoin (by omega) (fun _ => by omega) hfj

/-- **Main Theorem 2 (Counterexample of every order `N ≥ 12`):** For every integer
`N ≥ 12`, there exists a connected graph `G` on `N` vertices which is NOT a
standard fast join (in fact, neither complete nor a graph join), yet has
`EPTS(G) = PTS(G) = {1}` and `pt(G, B) = 1` for every proper zero forcing set `B`. -/
theorem counterexample_for_every_order_ge_12 (N : ℕ) (hN : 12 ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V = N ∧
      G.Connected ∧
      Gᶜ.Connected ∧
      ¬ IsStandardFastJoin G ∧
      EPTS G = {1} ∧
      PTS G = {1} ∧
      (∀ B (h : IsZeroForcingSet G B), B ≠ Set.univ → propTime G B h = 1) := by
  let a : Fin 3 → ℕ := fun i => if i.1 = 0 then N - 10 else 2
  let b : Fin 3 → ℕ := fun _ => 2
  have ha : ∀ i, 2 ≤ a i := by
    intro i
    dsimp only [a]
    split_ifs <;> omega
  have hb : ∀ j, 2 ≤ b j := fun _ => by dsimp only [b]; omega
  refine ⟨CrownVert 3 a b, inferInstance, inferInstance, crownBlowup 3 a b, ?_,
    crownBlowup_connected (by omega) (fun i => by have := ha i; omega)
      (fun j => by have := hb j; omega),
    crownBlowup_compl_connected (by omega) (fun i => by have := ha i; omega),
    crownBlowup_not_standardFastJoin (by omega) ha,
    crownBlowup_EPTS (by omega) ha hb,
    crownBlowup_PTS (by omega) ha hb,
    fun B h hne => crownBlowup_propTime_eq_one (by omega) ha hb h hne⟩
  simp only [CrownVert, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h3]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, a, b]
  change (if (0 : Fin 3).1 = 0 then N - 10 else 2) +
    ((if (1 : Fin 3).1 = 0 then N - 10 else 2) + (if (2 : Fin 3).1 = 0 then N - 10 else 2)) +
    (2 + (2 + 2)) = N
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  simp
  omega

#print axioms disproof_conjecture_1_8
#print axioms counterexample_for_every_order_ge_12
#print axioms crownBlowup_EPTS
#print axioms crownBlowup_PTS

end OpenZeroForcingFixedPt
