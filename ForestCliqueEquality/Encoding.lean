import ForestCliqueEquality.ForestStructure
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped BigOperators

namespace ForestCliqueEquality

namespace LeafForest

/-- Adjacency in the leaf-insertion representation. The first vertex of
a nonempty encoding is isolated or has a single neighbor. -/
def adjacent : {n : ℕ} → LeafForest n → Fin n → Fin n → Bool
  | _, .empty, i, _ => Fin.elim0 i
  | _, .insert g p, i, j =>
    Fin.cases (Fin.cases false (fun v => p == some v))
      (fun u => Fin.cases (p == some u) (g.adjacent u)) i j

@[simp] theorem adjacent_head_head {n : ℕ} (g : LeafForest n) (p : Option (Fin n)) :
    (g.insert p).adjacent 0 0 = false := rfl

@[simp] theorem adjacent_head_tail {n : ℕ} (g : LeafForest n) (p : Option (Fin n)) (j : Fin n) :
    (g.insert p).adjacent 0 j.succ = (p == some j) := rfl

@[simp] theorem adjacent_tail_head {n : ℕ} (g : LeafForest n) (p : Option (Fin n)) (i : Fin n) :
    (g.insert p).adjacent i.succ 0 = (p == some i) := rfl

@[simp] theorem adjacent_tail_tail {n : ℕ} (g : LeafForest n) (p : Option (Fin n)) (i j : Fin n) :
    (g.insert p).adjacent i.succ j.succ = g.adjacent i j := rfl

theorem adjacent_symm {n : ℕ} (g : LeafForest n) (i j : Fin n) :
    g.adjacent i j = g.adjacent j i := by
  induction g with
  | empty => exact Fin.elim0 i
  | insert g p ih =>
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [ih]

theorem degree_sum_adjacent {n : ℕ} (g : LeafForest n) (i : Fin n) :
    g.degree i = ∑ j, if g.adjacent i j then 1 else 0 := by
  induction g with
  | empty => exact Fin.elim0 i
  | @insert n g p ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      cases p with
      | none => simp [degree]
      | some u =>
        simp only [degree, Fin.cases_zero, Option.isSome_some, if_true, adjacent_head_head,
          adjacent_head_tail, Bool.false_eq_true, if_false, Nat.zero_add, beq_iff_eq, Option.some.injEq]
        rw [Finset.sum_eq_single u]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
    | succ i =>
      rw [Fin.sum_univ_succ]
      simp only [degree, Fin.cases_succ, adjacent_tail_head, adjacent_tail_tail, beq_iff_eq]
      rw [← ih i, Nat.add_comm]

theorem edgewise_iff_adjacent {C : Type*} {n : ℕ} (g : LeafForest n)
    (R : (C → ℝ) → (C → ℝ) → Prop) (hR : ∀ x y, R x y ↔ R y x)
    (w : Fin n → C → ℝ) :
    g.edgewise R w ↔ ∀ i j, g.adjacent i j = true → R (w i) (w j) := by
  induction g with
  | empty =>
    simp only [edgewise, true_iff]
    intro i
    exact Fin.elim0 i
  | @insert n g p ih =>
    constructor
    · intro hh i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          have h : p = some j := by simpa using hij
          subst p
          exact hh.2
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          have h : p = some i := by simpa using hij
          subst p
          exact (hR (w 0) (w i.succ)).mp hh.2
        | succ j =>
          exact (ih (fun v => w v.succ)).mp hh.1 i j (by simpa using hij)
    · intro h
      refine ⟨(ih (fun v => w v.succ)).mpr (fun i j hi => h i.succ j.succ (by simpa using hi)), ?_⟩
      cases p with
      | none => trivial
      | some u => exact h 0 u.succ (by simp)

end LeafForest

section FiniteGraphs

open SimpleGraph

set_option maxHeartbeats 800000 in
private theorem acyclic_exists_small_degree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    ∃ i, G.degree i ≤ 1 := by
  classical
  let v : V := Classical.arbitrary V
  let c := G.connectedComponentMk v
  have hdegree (u : c) : c.toSimpleGraph.degree u = G.degree u.1 := by
    have hsub : G.neighborSet u.1 ⊆ c.supp := by
      intro y hy
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      have ha : G.Adj u.1 y := hy
      exact (SimpleGraph.ConnectedComponent.sound ha.symm.reachable).trans u.2
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun z => ⟨⟨z.1, hsub z.2⟩, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  by_cases hc : Nontrivial c
  · letI : Nontrivial c := hc
    obtain ⟨u, hu⟩ := (hG.isTree_connectedComponent c).exists_vert_degree_one_of_nontrivial
    exact ⟨u.1, (hdegree u).symm.trans_le hu.le⟩
  · letI : Subsingleton c := not_nontrivial_iff_subsingleton.mp hc
    let u : c := ⟨v, rfl⟩
    have hzero : c.toSimpleGraph.degree u = 0 := by simp
    exact ⟨u.1, (hdegree u).symm.trans_le (hzero.trans_le (Nat.zero_le _))⟩

private theorem exists_encoding_card (k : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = k → G.IsAcyclic →
      ∃ (n : ℕ) (e : Fin n ≃ V) (g : LeafForest n),
        ∀ i j, g.adjacent i j = true ↔ G.Adj (e i) (e j) := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ G hk hG
    by_cases hz : k = 0
    · haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp (hk.trans hz)
      let e : Fin 0 ≃ V := Equiv.equivOfIsEmpty _ _
      exact ⟨0, e, .empty, fun i => Fin.elim0 i⟩
    · haveI : Nonempty V := Fintype.card_pos_iff.mp (hk.symm ▸ Nat.zero_lt_of_ne_zero hz)
      obtain ⟨r, hr⟩ := acyclic_exists_small_degree G hG
      let S : Set V := {v | v ≠ r}
      have hlt : Fintype.card S < k := by
        rw [← hk]
        exact Fintype.card_subtype_lt (x := r) (by simp [S])
      obtain ⟨n, e₀, g₀, hg₀⟩ :=
        ih (Fintype.card S) hlt S (G.induce S) rfl (hG.induce S)
      let e : Fin (n+1) ≃ V :=
        (finSuccEquiv n).trans ((Equiv.optionCongr e₀).trans (Equiv.optionSubtypeNe r))
      have he₀ : e 0 = r := rfl
      have hes (i : Fin n) : e i.succ = (e₀ i).1 := rfl
      have huniq {x y : V} (hx : G.Adj r x) (hy : G.Adj r y) : x = y := by
        change (G.neighborFinset r).card ≤ 1 at hr
        exact (Finset.card_le_one.mp hr _ ((G.mem_neighborFinset r x).mpr hx)
          _ ((G.mem_neighborFinset r y).mpr hy))
      by_cases hnb : ∃ i : Fin n, G.Adj r (e i.succ)
      · obtain ⟨p, hp⟩ := hnb
        have hnb' (j : Fin n) : p = j ↔ G.Adj r (e j.succ) := by
          constructor
          · rintro rfl
            exact hp
          · intro h
            exact Fin.succ_inj.mp (e.injective (huniq hp h))
        refine ⟨n+1, e, .insert g₀ (some p), ?_⟩
        intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · simp [he₀]
        · simpa [he₀] using hnb' _
        · simpa [he₀, G.adj_comm] using hnb' _
        · simpa [hes] using hg₀ _ _
      · have hnb' (j : Fin n) : ¬ G.Adj r (e j.succ) := fun h => hnb ⟨j, h⟩
        refine ⟨n+1, e, .insert g₀ none, ?_⟩
        intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · simp [he₀]
        · simp [he₀, hnb']
        · simp [he₀, G.adj_comm, hnb']
        · simpa [hes] using hg₀ _ _

/-- Every Mathlib finite acyclic simple graph has a leaf-insertion enumeration. -/
theorem exists_encoding {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ (n : ℕ) (e : Fin n ≃ V) (g : LeafForest n),
      ∀ i j, g.adjacent i j = true ↔ G.Adj (e i) (e j) :=
  exists_encoding_card (Fintype.card V) V G rfl hG

end FiniteGraphs

end ForestCliqueEquality
