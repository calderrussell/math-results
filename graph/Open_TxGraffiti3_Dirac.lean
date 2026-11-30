import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# TxGraffiti Conjecture 3 for Dirac Regular Graphs ($r \ge n/2$)

We resolve the Dirac regular regime ($2r \ge n$) of TxGraffiti Conjecture 3
(Davila–Brimkov–Pepper, arXiv:2507.17780, open since 2020):
for every finite $r$-regular simple graph $G$ on $n$ vertices with $r \ge n/2$
(and $r \ge 1$), the independent domination number $i(G)$ satisfies
$$i(G) \le \mu^*(G),$$
where $\mu^*(G)$ is the minimum cardinality of a maximal matching (saturation number /
edge domination number $\gamma_e(G)$).

## Main Results
1. `exists_maximal_clique_two_mul_add_omega_le` (Theorem 1):
   Every finite $d$-regular simple graph $H$ with $\omega(H) \le d$ (no $K_{d+1}$ component)
   contains a maximal clique $C$ satisfying $2|C| + \omega(H) \le 2d + 2$.
2. `txgraffiti3_dirac_strong` (Theorem 2a):
   Every finite $r$-regular simple graph $G$ of order $n$ with $2r \ge n$ whose complement
   does not split into two $K_{n/2}$ components (i.e., $G \not\cong K_{r,r}$) satisfies
   $2 i(G) + \alpha(G) \le n$.
3. `txgraffiti3_dirac` (Theorem 2b):
   Every finite $r$-regular simple graph $G$ of order $n$ with $2r \ge n$ and $r \ge 1$
   satisfies $i(G) \le \mu^*(G)$.
-/

open Finset SimpleGraph

namespace TxGraffiti3Dirac

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `I : Finset V` is an independent set of `G` if no two vertices in `I` are adjacent. -/
def IsIndep (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- A subset `I : Finset V` is a maximal independent set (equivalently, an independent dominating
set) of `G`. -/
def IsMaximalIndep (G : SimpleGraph V) (I : Finset V) : Prop :=
  IsIndep G I ∧ ∀ v : V, v ∉ I → ∃ u ∈ I, G.Adj u v

/-- A subset `C : Finset V` is a clique of `H` if any two distinct vertices in `C` are adjacent. -/
def IsCliqueSet (H : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → H.Adj u v

/-- A subset `C : Finset V` is a maximal clique of `H`. -/
def IsMaximalClique (H : SimpleGraph V) (C : Finset V) : Prop :=
  IsCliqueSet H C ∧ ∀ v : V, v ∉ C → ∃ u ∈ C, ¬ H.Adj u v

/-- A matching `M` in `G` is a finite set of edges of `G` that are pairwise vertex-disjoint. -/
def IsMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- The set of vertices incident to some edge of a matching `M`. -/
noncomputable def matchedVerts (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ M, v ∈ e)

/-- A matching `M` is maximal if the set of unmatched vertices is independent. -/
def IsMaximalMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsMatching G M ∧ IsIndep G (Finset.univ \ matchedVerts M)

/-- The independent domination number `i(G)` is the minimum cardinality of a maximal independent
set of `G`. -/
noncomputable def indepDomNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ I : Finset V, IsMaximalIndep G I ∧ I.card = k}

/-- The independence number `α(G)` is the maximum cardinality of an independent set of `G`. -/
noncomputable def indepNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ I : Finset V, IsIndep G I ∧ I.card = k}

/-- The clique number `ω(H)` is the maximum cardinality of a clique of `H`. -/
noncomputable def cliqueNum (H : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset V, IsCliqueSet H C ∧ C.card = k}

/-- The saturation number / edge domination number `μ*(G)` is the minimum cardinality of a
maximal matching of `G`. -/
noncomputable def minMaximalMatchingNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ M : Finset (Sym2 V), IsMaximalMatching G M ∧ M.card = k}

/-- `G` is a balanced complete bipartite graph `K_{m,m}` if its vertex set partitions into two
equal-sized independent sets with all cross-edges present. -/
def IsBalancedCompleteBipartite (G : SimpleGraph V) : Prop :=
  ∃ K : Finset V, 2 * K.card = Fintype.card V ∧
    ∀ u v : V, G.Adj u v ↔ ((u ∈ K ∧ v ∉ K) ∨ (u ∉ K ∧ v ∈ K))

/-- Every finite clique extends to a maximal clique. -/
lemma exists_maximalClique_superset (H : SimpleGraph V) (C₀ : Finset V) (hC₀ : IsCliqueSet H C₀) :
    ∃ C : Finset V, C₀ ⊆ C ∧ IsMaximalClique H C := by
  classical
  let S := Finset.univ.powerset.filter (fun C => C₀ ⊆ C ∧ IsCliqueSet H C)
  have hS : S.Nonempty := ⟨C₀, by simp [S, hC₀]⟩
  obtain ⟨C, hCm, hmax⟩ := Finset.exists_max_image S Finset.card hS
  have hCmem := Finset.mem_filter.mp hCm
  refine ⟨C, hCmem.2.1, hCmem.2.2, ?_⟩
  intro v hv
  by_contra h
  push Not at h
  have hCv : IsCliqueSet H (insert v C) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxC <;>
    rcases Finset.mem_insert.mp hy with rfl | hyC
    · exact (hxy rfl).elim
    · exact (h y hyC).symm
    · exact h x hxC
    · exact hCmem.2.2 x hxC y hyC hxy
  have hmem' : insert v C ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨hCmem.2.1.trans (Finset.subset_insert v C), hCv⟩
  have hle := hmax (insert v C) hmem'
  rw [Finset.card_insert_of_notMem hv] at hle
  omega

/-- Every finite independent set extends to a maximal independent set. -/
lemma exists_maximalIndep_superset (G : SimpleGraph V) (I₀ : Finset V) (hI₀ : IsIndep G I₀) :
    ∃ I : Finset V, I₀ ⊆ I ∧ IsMaximalIndep G I := by
  classical
  let S := Finset.univ.powerset.filter (fun I => I₀ ⊆ I ∧ IsIndep G I)
  have hS : S.Nonempty := ⟨I₀, by simp [S, hI₀]⟩
  obtain ⟨I, hIm, hmax⟩ := Finset.exists_max_image S Finset.card hS
  have hImem := Finset.mem_filter.mp hIm
  refine ⟨I, hImem.2.1, hImem.2.2, ?_⟩
  intro v hv
  by_contra h
  push Not at h
  have hIv : IsIndep G (insert v I) := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hxI <;>
    rcases Finset.mem_insert.mp hy with rfl | hyI
    · exact G.loopless.irrefl _
    · exact fun hadj => h y hyI hadj.symm
    · exact h x hxI
    · exact hImem.2.2 x hxI y hyI
  have hmem' : insert v I ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨hImem.2.1.trans (Finset.subset_insert v I), hIv⟩
  have hle := hmax (insert v I) hmem'
  rw [Finset.card_insert_of_notMem hv] at hle
  omega

/-- Cliques in `Gᶜ` are precisely independent sets in `G`. -/
lemma isCliqueSet_compl_iff (G : SimpleGraph V) (S : Finset V) :
    IsCliqueSet Gᶜ S ↔ IsIndep G S := by
  constructor
  · intro h u hu v hv hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    exact (h u hu v hv hne).2 hadj
  · intro h u hu v hv hne
    exact ⟨hne, h u hu v hv⟩

/-- Maximal cliques in `Gᶜ` are precisely maximal independent sets in `G`. -/
lemma isMaximalClique_compl_iff (G : SimpleGraph V) (S : Finset V) :
    IsMaximalClique Gᶜ S ↔ IsMaximalIndep G S := by
  constructor
  · rintro ⟨hcliq, hmax⟩
    refine ⟨(isCliqueSet_compl_iff G S).mp hcliq, ?_⟩
    intro v hv
    obtain ⟨u, hu, hnot⟩ := hmax v hv
    refine ⟨u, hu, ?_⟩
    have hne : u ≠ v := fun heq => hv (heq ▸ hu)
    by_contra hna
    exact hnot ⟨hne, hna⟩
  · rintro ⟨hind, hmax⟩
    refine ⟨(isCliqueSet_compl_iff G S).mpr hind, ?_⟩
    intro v hv
    obtain ⟨u, hu, hadj⟩ := hmax v hv
    exact ⟨u, hu, fun h => h.2 hadj⟩

/-- Every finite graph attains its clique number `ω(H)`. -/
lemma exists_clique_card_eq_cliqueNum (H : SimpleGraph V) :
    ∃ A : Finset V, IsCliqueSet H A ∧ A.card = cliqueNum H := by
  classical
  let T : Set ℕ := {k : ℕ | ∃ C : Finset V, IsCliqueSet H C ∧ C.card = k}
  have hne : T.Nonempty := ⟨0, ∅, by intro u hu; simp at hu, rfl⟩
  have hbdd : BddAbove T := ⟨Fintype.card V, by
    rintro k ⟨C, _, rfl⟩; exact Finset.card_le_univ C⟩
  exact Nat.sSup_mem hne hbdd

/-- Every clique has size at most `ω(H)`. -/
lemma card_le_cliqueNum (H : SimpleGraph V) {C : Finset V} (hC : IsCliqueSet H C) :
    C.card ≤ cliqueNum H := by
  apply le_csSup
  · exact ⟨Fintype.card V, by rintro k ⟨C', _, rfl⟩; exact Finset.card_le_univ C'⟩
  · exact ⟨C, hC, rfl⟩

/-- Every independent set has size at most `α(G)`. -/
lemma card_le_indepNum (G : SimpleGraph V) {I : Finset V} (hI : IsIndep G I) :
    I.card ≤ indepNum G := by
  apply le_csSup
  · exact ⟨Fintype.card V, by rintro k ⟨I', _, rfl⟩; exact Finset.card_le_univ I'⟩
  · exact ⟨I, hI, rfl⟩

/-- `indepNum G = cliqueNum Gᶜ`. -/
lemma indepNum_eq_cliqueNum_compl (G : SimpleGraph V) :
    indepNum G = cliqueNum Gᶜ := by
  unfold indepNum cliqueNum
  congr 1; ext k
  simp [isCliqueSet_compl_iff]

/-- Every maximal independent set has size at least `i(G)`. -/
lemma indepDomNum_le_card (G : SimpleGraph V) {I : Finset V} (hI : IsMaximalIndep G I) :
    indepDomNum G ≤ I.card :=
  Nat.sInf_le ⟨I, hI, rfl⟩

/-- Every finite graph has a maximal matching attaining `μ*(G)`. -/
lemma exists_maximalMatching_card_eq (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsMaximalMatching G M ∧ M.card = minMaximalMatchingNum G := by
  classical
  have hex : ∃ M : Finset (Sym2 V), IsMaximalMatching G M := by
    let S := (Finset.univ : Finset (Sym2 V)).powerset.filter (IsMatching G)
    have hS : S.Nonempty := ⟨∅, by simp [S, IsMatching]⟩
    obtain ⟨M, hMm, hmax⟩ := Finset.exists_max_image S Finset.card hS
    have hM := (Finset.mem_filter.mp hMm).2
    refine ⟨M, hM, ?_⟩
    intro u hu v hv hadj
    have hu' : ∀ e ∈ M, u ∉ e := by
      intro e he hmem
      exact (Finset.mem_sdiff.mp hu).2 (by simp [matchedVerts]; exact ⟨e, he, hmem⟩)
    have hv' : ∀ e ∈ M, v ∉ e := by
      intro e he hmem
      exact (Finset.mem_sdiff.mp hv).2 (by simp [matchedVerts]; exact ⟨e, he, hmem⟩)
    let e₀ := s(u, v)
    have he₀_not : e₀ ∉ M := fun h => hu' e₀ h (by simp [e₀])
    have hM' : IsMatching G (insert e₀ M) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact hadj
        · exact hM.1 e heM
      · intro e₁ he₁ e₂ he₂ hne x ⟨hx₁, hx₂⟩
        rcases Finset.mem_insert.mp he₁ with rfl | he₁M <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂M
        · exact hne rfl
        · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
          · exact hu' e₂ he₂M hx₂
          · exact hv' e₂ he₂M hx₂
        · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
          · exact hu' e₁ he₁M hx₁
          · exact hv' e₁ he₁M hx₁
        · exact hM.2 e₁ he₁M e₂ he₂M hne x ⟨hx₁, hx₂⟩
    have hmem' : insert e₀ M ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact hM'
    have hle := hmax (insert e₀ M) hmem'
    rw [Finset.card_insert_of_notMem he₀_not] at hle
    omega
  obtain ⟨M₀, hM₀⟩ := hex
  exact Nat.sInf_mem (s := {k : ℕ | ∃ M : Finset (Sym2 V), IsMaximalMatching G M ∧ M.card = k}) ⟨M₀.card, M₀, hM₀, rfl⟩

/-- A matching `M` covers exactly `2 * M.card` vertices. -/
lemma card_matchedVerts (G : SimpleGraph V) {M : Finset (Sym2 V)} (hM : IsMatching G M) :
    (matchedVerts M).card = 2 * M.card := by
  classical
  have hbij : matchedVerts M = M.biUnion (fun e => Finset.univ.filter (fun v => v ∈ e)) := by
    ext v; simp [matchedVerts]
  rw [hbij, Finset.card_biUnion]
  · have heach : ∀ e ∈ M, (Finset.univ.filter (fun v : V => v ∈ e)).card = 2 := by
      intro e he
      have hedge : e ∈ G.edgeSet := hM.1 e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := G.ne_of_adj hedge
        have hset : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
          ext v; simp [Sym2.mem_iff]
        rw [hset, Finset.card_pair hab]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e₁ he₁ e₂ he₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hM.2 e₁ he₁ e₂ he₂ hne v ⟨(Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2⟩

/-- In any graph `G`, `Fintype.card V ≤ 2 * minMaximalMatchingNum G + indepNum G`. -/
lemma card_le_two_mul_minMaximalMatchingNum_add_indepNum (G : SimpleGraph V) :
    Fintype.card V ≤ 2 * minMaximalMatchingNum G + indepNum G := by
  classical
  obtain ⟨M, ⟨hM, hZ_indep⟩, hM_card⟩ := exists_maximalMatching_card_eq G
  have hZ_le : (Finset.univ \ matchedVerts M).card ≤ indepNum G :=
    card_le_indepNum G hZ_indep
  have hV : (matchedVerts M).card + (Finset.univ \ matchedVerts M).card = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hle : (matchedVerts M).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  rw [card_matchedVerts G hM, hM_card] at hV
  omega

/-- **Double-counting bound**: In any `r`-regular graph with `r ≥ 1`, every independent set `I`
satisfies `2 * I.card ≤ Fintype.card V`. -/
lemma two_mul_card_le_card_of_isRegularOfDegree_pos
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hreg : G.IsRegularOfDegree r) {I : Finset V} (hI : IsIndep G I) :
    2 * I.card ≤ Fintype.card V := by
  classical
  let E := (I ×ˢ (Finset.univ \ I)).filter (fun p => G.Adj p.1 p.2)
  have hleft : E.card = I.card * r := by
    have hbi : E = I.biUnion
        (fun u => ((Finset.univ \ I).filter (fun v => G.Adj u v)).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨u, v⟩; simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨hu, hv⟩, h⟩ => ⟨u, hu, v, ⟨hv, h⟩, rfl⟩, by rintro ⟨a, ha, b, ⟨hb, h⟩, heq⟩; cases heq; exact ⟨⟨ha, hb⟩, h⟩⟩
    rw [hbi, Finset.card_biUnion]
    · have hdeg : ∀ u ∈ I, (((Finset.univ \ I).filter (fun v => G.Adj u v)).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩).card = r := by
        intro u hu
        rw [Finset.card_map]
        have heq : (Finset.univ \ I).filter (fun v => G.Adj u v) = G.neighborFinset u := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            mem_neighborFinset]
          exact ⟨fun h => h.2, fun hadj => ⟨fun hv => hI u hu v hv hadj, hadj⟩⟩
        rw [heq, G.card_neighborFinset_eq_degree, hreg u]
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hright : E.card ≤ (Finset.univ \ I).card * r := by
    have hbi : E = (Finset.univ \ I).biUnion
        (fun v => (I.filter (fun u => G.Adj u v)).map
          ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨u, v⟩; simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨hu, hv⟩, h⟩ => ⟨v, hv, u, ⟨hu, h⟩, rfl⟩, by rintro ⟨b, hb, a, ⟨ha, h⟩, heq⟩; cases heq; exact ⟨⟨ha, hb⟩, h⟩⟩
    rw [hbi, Finset.card_biUnion]
    · calc ∑ v ∈ Finset.univ \ I, ((I.filter (fun u => G.Adj u v)).map
              ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩).card
          = ∑ v ∈ Finset.univ \ I, (I.filter (fun u => G.Adj u v)).card :=
            Finset.sum_congr rfl (fun _ _ => Finset.card_map _)
        _ ≤ ∑ v ∈ Finset.univ \ I, r := by
            apply Finset.sum_le_sum
            intro v _
            have hsub : I.filter (fun u => G.Adj u v) ⊆ G.neighborFinset v := by
              intro u hu
              rw [mem_neighborFinset]
              exact (Finset.mem_filter.mp hu).2.symm
            calc (I.filter (fun u => G.Adj u v)).card
                ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
              _ = G.degree v := G.card_neighborFinset_eq_degree v
              _ = r := hreg v
        _ = (Finset.univ \ I).card * r := by simp
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
  have hle : I.card * r ≤ (Finset.univ \ I).card * r := hleft ▸ hright
  have hcard : I.card ≤ (Finset.univ \ I).card := Nat.le_of_mul_le_mul_right hle hr
  have hsdiff : (Finset.univ \ I).card = Fintype.card V - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  have hI_le : I.card ≤ Fintype.card V := Finset.card_le_univ I
  omega

/-- Complement of a `d`-regular graph on `n` vertices is `(n - 1 - d)`-regular. -/
lemma isRegularOfDegree_compl (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) :
    Hᶜ.IsRegularOfDegree (Fintype.card V - 1 - d) := by
  classical
  intro v
  rw [← Hᶜ.card_neighborFinset_eq_degree]
  have hpart : Hᶜ.neighborFinset v = (Finset.univ.erase v) \ H.neighborFinset v := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      compl_adj]
    exact ⟨fun ⟨hne, hna⟩ => ⟨hne.symm, hna⟩, fun ⟨hne, hna⟩ => ⟨hne.symm, hna⟩⟩
  have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := by
    intro u hu
    rw [Finset.mem_erase]
    exact ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)).symm, Finset.mem_univ u⟩
  rw [hpart, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, H.card_neighborFinset_eq_degree, hreg v]

/-- If `U : Finset V` is a union of connected components of a `d`-regular graph `H`
(no edges between `U` and `Uᶜ`) with `d + 2 ≤ U.card`, then `H` contains a maximal clique
`C ⊆ U` satisfying `2 * C.card ≤ U.card`. -/
lemma exists_maximalClique_in_closed_component
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d)
    {U : Finset V} (hclosed : ∀ u ∈ U, ∀ x : V, H.Adj u x → x ∈ U)
    (hU_card : d + 2 ≤ U.card) :
    ∃ C : Finset V, IsMaximalClique H C ∧ 2 * C.card ≤ U.card := by
  classical
  -- Restrict H to the subtype {x // x ∈ U}
  let H₀ : SimpleGraph {x // x ∈ U} := H.induce (U : Set V)
  have hH₀_reg : H₀.IsRegularOfDegree d := by
    intro ⟨u, hu⟩
    rw [← H₀.card_neighborFinset_eq_degree]
    have hbij : (H₀.neighborFinset ⟨u, hu⟩).card = (H.neighborFinset u).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact hw
      · intro w₁ _ w₂ _ heq
        exact Subtype.ext heq
      · intro x hx
        rw [mem_neighborFinset] at hx
        exact ⟨⟨x, hclosed u hu x hx⟩, by rw [mem_neighborFinset]; exact hx, rfl⟩
    rw [hbij, H.card_neighborFinset_eq_degree, hreg u]
  have hcard_sub : Fintype.card {x // x ∈ U} = U.card := Fintype.card_coe U
  have hG₀_reg : H₀ᶜ.IsRegularOfDegree (U.card - 1 - d) := by
    have := isRegularOfDegree_compl H₀ hH₀_reg
    rwa [hcard_sub] at this
  have hr₀ : 1 ≤ U.card - 1 - d := by omega
  obtain ⟨I₀, _, hI₀_max⟩ := exists_maximalIndep_superset H₀ᶜ ∅ (by intro x hx; simp at hx)
  have hI₀_bound : 2 * I₀.card ≤ U.card := by
    have := two_mul_card_le_card_of_isRegularOfDegree_pos H₀ᶜ hr₀ hG₀_reg hI₀_max.1
    rwa [hcard_sub] at this
  have hI₀_cliq : IsMaximalClique H₀ I₀ := by
    have h := (isMaximalClique_compl_iff H₀ᶜ I₀).mpr hI₀_max
    rwa [compl_compl] at h
  -- Lift I₀ back to Finset V
  let C : Finset V := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hC_card : C.card = I₀.card := Finset.card_map _
  refine ⟨C, ⟨?_, ?_⟩, hC_card ▸ hI₀_bound⟩
  · intro u hu v hv hne
    rcases Finset.mem_map.mp hu with ⟨⟨u', hu'⟩, huI, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨⟨v', hv'⟩, hvI, rfl⟩
    exact hI₀_cliq.1 ⟨u', hu'⟩ huI ⟨v', hv'⟩ hvI (fun heq => hne (congrArg Subtype.val heq))
  · intro v hv
    by_cases hvU : v ∈ U
    · have hvI : ⟨v, hvU⟩ ∉ I₀ := fun h => hv (Finset.mem_map.mpr ⟨⟨v, hvU⟩, h, rfl⟩)
      obtain ⟨⟨u, huU⟩, huI, hna⟩ := hI₀_cliq.2 ⟨v, hvU⟩ hvI
      exact ⟨u, Finset.mem_map.mpr ⟨⟨u, huU⟩, huI, rfl⟩, hna⟩
    · -- C is nonempty since U is nonempty and I₀ is maximal in H₀
      have hI₀_ne : I₀.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u₀, hu₀⟩ := hU_ne
        obtain ⟨w, hw, _⟩ := hI₀_cliq.2 ⟨u₀, hu₀⟩ (by simp [hemp])
        simp [hemp] at hw
      obtain ⟨⟨u, huU⟩, huI⟩ := hI₀_ne
      exact ⟨u, Finset.mem_map.mpr ⟨⟨u, huU⟩, huI, rfl⟩, fun hadj => hvU (hclosed u huU v hadj)⟩

/-- **Theorem 1 (Clique–Degree Inequality for Regular Graphs)**:
Every finite `d`-regular simple graph `H` on a nonempty vertex set with `ω(H) ≤ d`
contains a maximal clique `C` satisfying `2 * C.card + ω(H) ≤ 2 * d + 2`. -/
theorem exists_maximal_clique_two_mul_add_omega_le
    (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V] {d : ℕ}
    (hreg : H.IsRegularOfDegree d) (hω : cliqueNum H ≤ d) :
    ∃ C : Finset V, IsMaximalClique H C ∧ 2 * C.card + cliqueNum H ≤ 2 * d + 2 := by
  classical
  obtain ⟨A, hA_cliq, hA_card⟩ := exists_clique_card_eq_cliqueNum H
  set ω := cliqueNum H with hω_def
  have hω_pos : 1 ≤ ω := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : ({v₀} : Finset V).card ≤ ω :=
      card_le_cliqueNum H (by intro x hx y hy hne; simp at hx hy; exact (hne (hx.trans hy.symm)).elim)
    simpa using h1
  -- Every vertex a ∈ A has exactly d + 1 - ω neighbors outside A
  have hA_ext : ∀ a ∈ A, ((H.neighborFinset a) \ A).card = d + 1 - ω := by
    intro a ha
    have hsub : A.erase a ⊆ H.neighborFinset a := by
      intro x hx
      rw [mem_neighborFinset]
      exact hA_cliq a ha x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
    have hsplit : (H.neighborFinset a) \ A = (H.neighborFinset a) \ (A.erase a) := by
      ext x
      simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_erase]
      constructor
      · rintro ⟨hadj, hna⟩; exact ⟨hadj, fun h => hna h.2⟩
      · rintro ⟨hadj, hne⟩; exact ⟨hadj, fun hxa => hne ⟨(H.ne_of_adj hadj).symm, hxa⟩⟩
    rw [hsplit, Finset.card_sdiff_of_subset hsub, H.card_neighborFinset_eq_degree, hreg a,
      Finset.card_erase_of_mem ha, hA_card]
    omega
  -- Let B be the set of vertices outside A with at least one neighbor in A
  let B : Finset V := (Finset.univ \ A).filter (fun w => (A.filter (fun a => H.Adj w a)).Nonempty)
  let k : V → ℕ := fun w => (A.filter (fun a => H.Adj w a)).card
  -- Case 1: Some w ∈ B has 2 * k w ≤ ω
  by_cases hcase1 : ∃ w ∈ B, 2 * k w ≤ ω
  · obtain ⟨w, hwB, hkw⟩ := hcase1
    have hw_notA : w ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwB).1).2
    obtain ⟨a, ha_mem⟩ := (Finset.mem_filter.mp hwB).2
    have haA : a ∈ A := (Finset.mem_filter.mp ha_mem).1
    have hwa : H.Adj w a := (Finset.mem_filter.mp ha_mem).2
    have hpair : IsCliqueSet H ({a, w} : Finset V) := by
      intro x hx y hy hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact hwa.symm
      · exact hwa
      · exact (hne rfl).elim
    obtain ⟨C, hsubC, hC_max⟩ := exists_maximalClique_superset H {a, w} hpair
    have haC : a ∈ C := hsubC (by simp)
    have hwC : w ∈ C := hsubC (by simp)
    have hC_inter : C ∩ A ⊆ A.filter (fun x => H.Adj w x) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      rw [Finset.mem_filter]
      exact ⟨hx.2, hC_max.1 w hwC x hx.1 (fun heq => hw_notA (heq ▸ hx.2))⟩
    have hC_sdiff : C \ A ⊆ (H.neighborFinset a) \ A := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨?_, hx.2⟩
      rw [mem_neighborFinset]
      exact hC_max.1 a haC x hx.1 (fun heq => hx.2 (heq ▸ haA))
    have hC_split : C.card = (C ∩ A).card + (C \ A).card := by
      rw [add_comm, Finset.card_sdiff_add_card_inter]
    have h1 : (C ∩ A).card ≤ k w := Finset.card_le_card hC_inter
    have h2 : (C \ A).card ≤ d + 1 - ω := (Finset.card_le_card hC_sdiff).trans_eq (hA_ext a haA)
    refine ⟨C, hC_max, ?_⟩
    omega
  · -- Case 2: Every w ∈ B has 2 * k w ≥ ω + 1
    push Not at hcase1
    have hB_ge : ∀ w ∈ B, ω + 1 ≤ 2 * k w := fun w hw => hcase1 w hw
    -- Subcase 2a: Some w ∈ B has a neighbor x ∉ A ∪ B
    by_cases hcase2a : ∃ w ∈ B, ∃ x : V, x ∉ A ∪ B ∧ H.Adj w x
    · obtain ⟨w, hwB, x, hx_notAB, hwx⟩ := hcase2a
      have hx_notA : x ∉ A := fun h => hx_notAB (Finset.mem_union_left B h)
      have hx_noA : ∀ a ∈ A, ¬ H.Adj x a := by
        intro a ha hadj
        apply hx_notAB
        apply Finset.mem_union_right A
        simp only [B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨hx_notA, ⟨a, Finset.mem_filter.mpr ⟨ha, hadj⟩⟩⟩
      have hpair : IsCliqueSet H ({w, x} : Finset V) := by
        intro u hu v hv hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (hne rfl).elim
        · exact hwx
        · exact hwx.symm
        · exact (hne rfl).elim
      obtain ⟨C, hsubC, hC_max⟩ := exists_maximalClique_superset H {w, x} hpair
      have hwC : w ∈ C := hsubC (by simp)
      have hxC : x ∈ C := hsubC (by simp)
      have hdisj : Disjoint C (A.filter (fun a => H.Adj w a)) := by
        rw [Finset.disjoint_left]
        intro a haC haF
        have haA : a ∈ A := (Finset.mem_filter.mp haF).1
        have hne : x ≠ a := fun heq => hx_notA (heq ▸ haA)
        exact hx_noA a haA (hC_max.1 x hxC a haC hne)
      have hunion_sub : C ∪ A.filter (fun a => H.Adj w a) ⊆ insert w (H.neighborFinset w) := by
        intro u hu
        rw [Finset.mem_insert, mem_neighborFinset]
        rcases Finset.mem_union.mp hu with huC | huF
        · by_cases huw : u = w
          · exact Or.inl huw
          · exact Or.inr (hC_max.1 w hwC u huC (Ne.symm huw))
        · exact Or.inr (Finset.mem_filter.mp huF).2
      have hcard_le : C.card + k w ≤ d + 1 := by
        calc C.card + k w
            = (C ∪ A.filter (fun a => H.Adj w a)).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (insert w (H.neighborFinset w)).card := Finset.card_le_card hunion_sub
          _ = d + 1 := by
              rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w),
                H.card_neighborFinset_eq_degree, hreg w]
      have hkw_ge := hB_ge w hwB
      refine ⟨C, hC_max, ?_⟩
      omega
    · -- Subcase 2b: U = A ∪ B is closed under H-adjacency
      push Not at hcase2a
      let U : Finset V := A ∪ B
      have hclosed : ∀ u ∈ U, ∀ x : V, H.Adj u x → x ∈ U := by
        intro u hu x hux
        rcases Finset.mem_union.mp hu with huA | huB
        · by_cases hxA : x ∈ A
          · exact Finset.mem_union_left B hxA
          · apply Finset.mem_union_right A
            simp only [B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact ⟨hxA, ⟨u, Finset.mem_filter.mpr ⟨huA, hux.symm⟩⟩⟩
        · by_contra hxU
          exact hcase2a u huB x hxU hux
      -- Double-count edges between A and B
      let EAB := (A ×ˢ B).filter (fun p => H.Adj p.1 p.2)
      have hEAB_left : EAB.card = ω * (d + 1 - ω) := by
        have hbi : EAB = A.biUnion
            (fun a => (B.filter (fun w => H.Adj a w)).map
              ⟨fun w => (a, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
          ext ⟨a, w⟩
          simp only [EAB, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
          exact ⟨fun ⟨⟨ha, hw⟩, h⟩ => ⟨a, ha, w, ⟨hw, h⟩, rfl⟩,
            by rintro ⟨a', ha', w', ⟨hw', h⟩, heq⟩; cases heq; exact ⟨⟨ha', hw'⟩, h⟩⟩
        rw [hbi, Finset.card_biUnion]
        · have heach : ∀ a ∈ A, ((B.filter (fun w => H.Adj a w)).map
              ⟨fun w => (a, w), fun _ _ h => (Prod.mk.inj h).2⟩).card = d + 1 - ω := by
            intro a ha
            rw [Finset.card_map]
            have heq : B.filter (fun w => H.Adj a w) = (H.neighborFinset a) \ A := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_sdiff, mem_neighborFinset, B,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨hw_notA, _⟩, hadj⟩; exact ⟨hadj, hw_notA⟩
              · rintro ⟨hadj, hw_notA⟩; exact ⟨⟨hw_notA, ⟨a, Finset.mem_filter.mpr ⟨ha, hadj.symm⟩⟩⟩, hadj⟩
            rw [heq, hA_ext a ha]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hA_card]
        · intro a₁ _ a₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [Finset.mem_map, Finset.mem_filter] at hp₁ hp₂
          rcases hp₁ with ⟨_, _, rfl⟩
          rcases hp₂ with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hEAB_right : EAB.card = ∑ w ∈ B, k w := by
        have hbi : EAB = B.biUnion
            (fun w => (A.filter (fun a => H.Adj a w)).map
              ⟨fun a => (a, w), fun _ _ h => (Prod.mk.inj h).1⟩) := by
          ext ⟨a, w⟩
          simp only [EAB, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
          exact ⟨fun ⟨⟨ha, hw⟩, h⟩ => ⟨w, hw, a, ⟨ha, h⟩, rfl⟩,
            by rintro ⟨w', hw', a', ⟨ha', h⟩, heq⟩; cases heq; exact ⟨⟨ha', hw'⟩, h⟩⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.card_map]
          congr 1; ext a; simp [H.adj_comm]
        · intro w₁ _ w₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [Finset.mem_map, Finset.mem_filter] at hp₁ hp₂
          rcases hp₁ with ⟨_, _, rfl⟩
          rcases hp₂ with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).2.symm
      have hB_bound : B.card ≤ 2 * (d + 1 - ω) := by
        have hsum : B.card * (ω + 1) ≤ 2 * EAB.card := by
          rw [hEAB_right, Finset.mul_sum]
          calc B.card * (ω + 1) = ∑ _w ∈ B, (ω + 1) := by simp
            _ ≤ ∑ w ∈ B, 2 * k w := Finset.sum_le_sum (fun w hw => hB_ge w hw)
        rw [hEAB_left] at hsum
        have hmul : B.card * (ω + 1) ≤ 2 * (d + 1 - ω) * (ω + 1) := by
          have : 2 * (ω * (d + 1 - ω)) ≤ 2 * (d + 1 - ω) * (ω + 1) := by
            calc 2 * (ω * (d + 1 - ω)) = 2 * (d + 1 - ω) * ω := by ring
              _ ≤ 2 * (d + 1 - ω) * (ω + 1) := Nat.mul_le_mul_left _ (Nat.le_succ ω)
          omega
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      -- Show U.card = ω + B.card and U.card ≥ d + 2
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro a ha haB
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp haB).1).2 ha
      have hU_card_eq : U.card = ω + B.card := by
        rw [Finset.card_union_of_disjoint hdisjAB, hA_card]
      have hU_ge_d2 : d + 2 ≤ U.card := by
        obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
        have hN_sub : insert a₀ (H.neighborFinset a₀) ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxN
          · exact Finset.mem_union_left B ha₀
          · exact hclosed a₀ (Finset.mem_union_left B ha₀) x ((SimpleGraph.mem_neighborFinset _ _ _).mp hxN)
        have hU_ge_d1 : d + 1 ≤ U.card := by
          calc d + 1 = (insert a₀ (H.neighborFinset a₀)).card := by
                rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self a₀),
                  H.card_neighborFinset_eq_degree, hreg a₀]
            _ ≤ U.card := Finset.card_le_card hN_sub
        by_contra hlt
        have hU_eq : U.card = d + 1 := by omega
        -- If U.card = d + 1, then U is a clique of size d + 1, contradicting ω(H) ≤ d
        have hU_cliq : IsCliqueSet H U := by
          intro u hu v hv hne
          have hNu_sub : H.neighborFinset u ⊆ U.erase u := by
            intro x hx
            rw [Finset.mem_erase]
            exact ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)).symm,
              hclosed u hu x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)⟩
          have hNu_eq : H.neighborFinset u = U.erase u := by
            apply Finset.eq_of_subset_of_card_le hNu_sub
            rw [Finset.card_erase_of_mem hu, hU_eq, H.card_neighborFinset_eq_degree, hreg u]
            omega
          rw [← mem_neighborFinset, hNu_eq, Finset.mem_erase]
          exact ⟨hne.symm, hv⟩
        have hle := card_le_cliqueNum H hU_cliq
        omega
      obtain ⟨C, hC_max, hC_bound⟩ := exists_maximalClique_in_closed_component H hreg hclosed hU_ge_d2
      refine ⟨C, hC_max, ?_⟩
      omega

/-- **Theorem 2a (Strong Inequality for Dirac Regular Graphs)**:
Every finite `r`-regular simple graph `G` of order `n` with `2 * r ≥ n` that is not a balanced
complete bipartite graph `K_{r,r}` satisfies `2 * i(G) + α(G) ≤ n`. -/
theorem txgraffiti3_dirac_strong
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hdirac : Fintype.card V ≤ 2 * r)
    (hnotKrr : ¬ IsBalancedCompleteBipartite G) :
    2 * indepDomNum G + indepNum G ≤ Fintype.card V := by
  classical
  set n := Fintype.card V with hn_def
  set d := n - 1 - r with hd_def
  have hG_deg_lt : r < n := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)).symm, Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hreg v₀, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ] at hle
    have hn_pos : 1 ≤ n := Fintype.card_pos
    omega
  have h2d2 : 2 * d + 2 ≤ n := by omega
  have hH_reg : Gᶜ.IsRegularOfDegree d := isRegularOfDegree_compl G hreg
  rw [indepNum_eq_cliqueNum_compl G]
  by_cases hω : cliqueNum Gᶜ ≤ d
  · -- Case A: ω(Gᶜ) ≤ d — apply Theorem 1 directly
    obtain ⟨C, hC_max, hC_bound⟩ :=
      exists_maximal_clique_two_mul_add_omega_le Gᶜ hH_reg hω
    have hi_le : indepDomNum G ≤ C.card :=
      indepDomNum_le_card G ((isMaximalClique_compl_iff G C).mp hC_max)
    omega
  · -- Case B: ω(Gᶜ) ≥ d + 1, so Gᶜ has a K_{d+1} component K
    obtain ⟨K, hK_cliq, hK_card⟩ := exists_clique_card_eq_cliqueNum Gᶜ
    have hK_le : K.card ≤ d + 1 := by
      obtain ⟨v₀, hv₀⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
      have hsub : K.erase v₀ ⊆ Gᶜ.neighborFinset v₀ := by
        intro x hx
        rw [mem_neighborFinset]
        exact hK_cliq v₀ hv₀ x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv₀, Gᶜ.card_neighborFinset_eq_degree, hH_reg v₀] at hle
      omega
    have hK_eq : K.card = d + 1 := by omega
    have hω_eq : cliqueNum Gᶜ = d + 1 := by omega
    -- K is closed under Gᶜ-adjacency, hence so is U := univ \ K
    have hK_closed : ∀ u ∈ K, ∀ x : V, Gᶜ.Adj u x → x ∈ K := by
      intro u hu x hux
      have hsub : K.erase u ⊆ Gᶜ.neighborFinset u := by
        intro y hy
        rw [mem_neighborFinset]
        exact hK_cliq u hu y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      have heq : K.erase u = Gᶜ.neighborFinset u := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem hu, hK_eq, Gᶜ.card_neighborFinset_eq_degree, hH_reg u]
        omega
      have hx_mem : x ∈ K.erase u := heq ▸ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hux)
      exact Finset.mem_of_mem_erase hx_mem
    let U : Finset V := Finset.univ \ K
    have hU_closed : ∀ u ∈ U, ∀ x : V, Gᶜ.Adj u x → x ∈ U := by
      intro u hu x hux
      rw [Finset.mem_sdiff] at hu ⊢
      refine ⟨Finset.mem_univ x, fun hxK => hu.2 (hK_closed x hxK u hux.symm)⟩
    have hU_card : U.card = n - (d + 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, hK_eq]
    have hU_ge_d2 : d + 2 ≤ U.card := by
      by_contra hlt
      have hU_eq : U.card = d + 1 := by omega
      -- Then U is also a clique of size d + 1 in Gᶜ, so G is K_{d+1, d+1}, contradicting hnotKrr!
      have hU_cliq : IsCliqueSet Gᶜ U := by
        intro u hu v hv hne
        have hNu_sub : Gᶜ.neighborFinset u ⊆ U.erase u := by
          intro x hx
          rw [Finset.mem_erase]
          exact ⟨(Gᶜ.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)).symm,
            hU_closed u hu x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)⟩
        have hNu_eq : Gᶜ.neighborFinset u = U.erase u := by
          apply Finset.eq_of_subset_of_card_le hNu_sub
          rw [Finset.card_erase_of_mem hu, hU_eq, Gᶜ.card_neighborFinset_eq_degree, hH_reg u]
          omega
        rw [← mem_neighborFinset, hNu_eq, Finset.mem_erase]
        exact ⟨hne.symm, hv⟩
      apply hnotKrr
      refine ⟨K, by omega, ?_⟩
      intro u v
      constructor
      · intro hadj
        have hne : u ≠ v := G.ne_of_adj hadj
        by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
        · exact ((hK_cliq u hu v hv hne).2 hadj).elim
        · exact Or.inl ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hv⟩
        · have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
          have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          exact ((hU_cliq u huU v hvU hne).2 hadj).elim
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · by_contra hna
          exact hv (hK_closed u hu v ⟨fun h => hv (h ▸ hu), hna⟩)
        · by_contra hna
          exact hu (hK_closed v hv u ⟨fun h => hu (h ▸ hv), fun h => hna h.symm⟩)
    obtain ⟨C, hC_max, hC_bound⟩ :=
      exists_maximalClique_in_closed_component Gᶜ hH_reg hU_closed hU_ge_d2
    have hi_le : indepDomNum G ≤ C.card :=
      indepDomNum_le_card G ((isMaximalClique_compl_iff G C).mp hC_max)
    omega

/-- **Theorem 2b (TxGraffiti Conjecture 3 for Dirac Regular Graphs)**:
Every finite `r`-regular simple graph `G` of order `n` with `2 * r ≥ n` and `r ≥ 1`
satisfies `i(G) ≤ μ*(G)`. -/
theorem txgraffiti3_dirac
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {r : ℕ}
    (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree r) (hdirac : Fintype.card V ≤ 2 * r) :
    indepDomNum G ≤ minMaximalMatchingNum G := by
  classical
  by_cases hKrr : IsBalancedCompleteBipartite G
  · -- Balanced complete bipartite case: G ≅ K_{r,r}, where i(G) ≤ r = μ*(G)
    obtain ⟨K, h2K, hbip⟩ := hKrr
    have hK_indep : IsIndep G K := by
      intro u hu v hv hadj
      rcases (hbip u v).mp hadj with ⟨_, hnv⟩ | ⟨hnu, _⟩
      · exact hnv hv
      · exact hnu hu
    have hK_ne : K.Nonempty := by
      have hn : 2 ≤ Fintype.card V := by
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have hpos : 0 < (G.neighborFinset v₀).card := by
          rw [G.card_neighborFinset_eq_degree, hreg v₀]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hne : v₀ ≠ w := G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)
        calc 2 = ({v₀, w} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ Fintype.card V := Finset.card_le_univ _
      exact Finset.card_pos.mp (by omega)
    have hK_max : IsMaximalIndep G K := by
      refine ⟨hK_indep, ?_⟩
      intro v hv
      obtain ⟨u, hu⟩ := hK_ne
      exact ⟨u, hu, (hbip u v).mpr (Or.inl ⟨hu, hv⟩)⟩
    have hi_le : indepDomNum G ≤ K.card := indepDomNum_le_card G hK_max
    -- Every maximal matching M of K_{m,m} must be a perfect matching (Z = ∅), so M.card = K.card
    obtain ⟨M, ⟨hM, hZ_indep⟩, hM_card⟩ := exists_maximalMatching_card_eq G
    have hMK : (matchedVerts M ∩ K).card = M.card := by
      have hbij : matchedVerts M ∩ K = M.biUnion (fun e => K.filter (fun v => v ∈ e)) := by
        ext v; simp only [Finset.mem_inter, matchedVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]; grind
      rw [hbij, Finset.card_biUnion]
      · have heach : ∀ e ∈ M, (K.filter (fun v : V => v ∈ e)).card = 1 := by
          intro e he
          have hedge : e ∈ G.edgeSet := hM.1 e he
          induction e using Sym2.ind with
          | _ a b =>
            rcases (hbip a b).mp hedge with ⟨ha, hnb⟩ | ⟨hna, hb⟩
            · have hset : K.filter (fun v : V => v ∈ s(a, b)) = {a} := by
                ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
                exact ⟨fun ⟨hvK, h⟩ => h.elim id (fun heq => (hnb (heq ▸ hvK)).elim),
                  fun heq => ⟨heq ▸ ha, Or.inl heq⟩⟩
              rw [hset, Finset.card_singleton]
            · have hset : K.filter (fun v : V => v ∈ s(a, b)) = {b} := by
                ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
                exact ⟨fun ⟨hvK, h⟩ => h.elim (fun heq => (hna (heq ▸ hvK)).elim) id,
                  fun heq => ⟨heq ▸ hb, Or.inr heq⟩⟩
              rw [hset, Finset.card_singleton]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_one]
      · intro e₁ he₁ e₂ he₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact hM.2 e₁ he₁ e₂ he₂ hne v ⟨(Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2⟩
    have hM_le_K : M.card ≤ K.card := by
      rw [← hMK]; exact Finset.card_le_card Finset.inter_subset_right
    have hM_eq_K : M.card = K.card := by
      by_contra hne
      have hlt : M.card < K.card := Nat.lt_of_le_of_ne hM_le_K hne
      have hZ_K : (K \ matchedVerts M).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff, hMK]
        omega
      have hZ_notK : ((Finset.univ \ K) \ matchedVerts M).Nonempty := by
        apply Finset.card_pos.mp
        have htot : (matchedVerts M ∩ (Finset.univ \ K)).card = M.card := by
          have hsum := Finset.card_inter_add_card_sdiff (matchedVerts M) K
          have h1 : matchedVerts M \ K = matchedVerts M ∩ (Finset.univ \ K) := by
            ext x; simp
          rw [h1, hMK, card_matchedVerts G hM] at hsum
          omega
        have hsub_card : (Finset.univ \ K).card = K.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ]; omega
        rw [Finset.card_sdiff, htot, hsub_card]
        omega
      obtain ⟨u, hu⟩ := hZ_K
      obtain ⟨v, hv⟩ := hZ_notK
      have huZ : u ∈ Finset.univ \ matchedVerts M :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, (Finset.mem_sdiff.mp hu).2⟩
      have hvZ : v ∈ Finset.univ \ matchedVerts M :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
      have huK : u ∈ K := (Finset.mem_sdiff.mp hu).1
      have hv_notK : v ∉ K := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
      exact hZ_indep u huZ v hvZ ((hbip u v).mpr (Or.inl ⟨huK, hv_notK⟩))
    omega
  · -- General Dirac case: combine Theorem 2a with n ≤ 2 * μ*(G) + α(G)
    have hstrong := txgraffiti3_dirac_strong G hreg hdirac hKrr
    have hmatch := card_le_two_mul_minMaximalMatchingNum_add_indepNum G
    omega

end TxGraffiti3Dirac

#print axioms TxGraffiti3Dirac.exists_maximal_clique_two_mul_add_omega_le
#print axioms TxGraffiti3Dirac.txgraffiti3_dirac_strong
#print axioms TxGraffiti3Dirac.txgraffiti3_dirac
