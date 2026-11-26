import ForestCliqueEquality.ActiveForest
import ForestCliqueEquality.GraphPartition
import ForestCliqueEquality.PrimalDual

open scoped BigOperators Matrix

namespace ForestCliqueEquality

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

omit [Fintype V] [DecidableEq V] in
private theorem decide_adj_symm (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    decide (G.Adj i j) = decide (G.Adj j i) := by
  rw [decide_eq_decide]
  exact G.adj_comm i j

/-- Sum the vertex weights and unordered edge interactions over all colorings. -/
noncomputable def graphPartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i) (w : V → C → ℝ) : ℝ :=
  GraphPartition.evaluate H hs (fun i j => decide (G.Adj i j)) (decide_adj_symm G) w

omit [DecidableEq C] in
/-- Express the partition function using Mathlib's finite set of unordered edges. -/
theorem graphPartition_eq_coloring_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i) (w : V → C → ℝ) :
    graphPartition G H hs w =
      ∑ x : V → C, (∏ v, w v (x v)) * (∏ e ∈ G.edgeFinset, Clique.edgeFactor H hs x e) := by
  unfold graphPartition GraphPartition.evaluate GraphPartition.kernelOn Clique.edgeProduct
  refine Finset.sum_congr rfl fun x _ => congrArg ((∏ v, w v (x v)) * ·) ?_
  have hsub : G.edgeFinset ⊆ (Finset.univ : Finset V).sym2 := by
    simp
  calc
    _ = ∏ e ∈ G.edgeFinset, Clique.edgeFactor
          (GraphPartition.maskedMatrix H (fun i j => decide (G.Adj i j)) x) _ id e := by
      apply Eq.symm
      refine Finset.prod_subset hsub ?_
      intro e _ he
      induction e using Sym2.inductionOn with
      | _ i j =>
        have h : ¬ G.Adj i j := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        simp [GraphPartition.maskedMatrix, h]
    _ = _ := by
      refine Finset.prod_congr rfl fun e he => ?_
      induction e using Sym2.inductionOn with
      | _ i j =>
        have h : G.Adj i j := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        simp [GraphPartition.maskedMatrix, h]

omit [DecidableEq C] in
private theorem compatible_comm (H : Matrix C C ℝ) (x y : C → ℝ) :
    Compatible H x y ↔ Compatible H y x := by
  have h (a b : C → ℝ) : Compatible H a b → Compatible H b a := by
    rintro ⟨c, hc, he⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    rw [he, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  exact ⟨h x y, h y x⟩

omit [DecidableEq V] in
private theorem degree_sum (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.degree i = ∑ j, if G.Adj i j then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact (Finset.sum_boole (R := ℕ) _ _).symm

/-- The quadratic product lower bound and the complete clique equality criterion
for every finite acyclic simple graph. The color matrix may have zero rows. -/
theorem graph_original_results (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic)
    [Nonempty C] (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j) (hS : H.IsHermitian)
    (hpos : OnePositiveEigenvalue hS) (w : V → C → ℝ) (hw : ∀ v i, 0 < w v i) :
    let hs := symmetric_entries_of_hermitian hS
    ((∏ v, primalFactor H (G.degree v) (w v)) ≤ graphPartition G H hs w) ∧
    (graphPartition G H hs w = (∏ v, Clique.factor H hs (G.degree v) (w v)) ↔
      H.rank = 1 ∨ ((∀ v, G.degree v ≤ 1) ∧ ∀ i j, G.Adj i j → Compatible H (w i) (w j))) := by
  dsimp only
  let hs := symmetric_entries_of_hermitian hS
  obtain ⟨n, e, g, he⟩ := exists_encoding G hG
  have hbool (i j : Fin n) : g.adjacent i j = decide (G.Adj (e i) (e j)) := by
    cases hh : g.adjacent i j
    · have h : ¬ G.Adj (e i) (e j) := by simpa [hh] using (he i j).symm
      simp [h]
    · have h := (he i j).mp hh
      simp [h]
  have hdeg (i : Fin n) : g.degree i = G.degree (e i) := by
    rw [LeafForest.degree_sum_adjacent, degree_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hbool]
  let u (i : Fin n) := w (e i)
  have hZ : g.partition H u = graphPartition G H hs w := by
    rw [← GraphPartition.evaluate_leafForest H hs]
    exact GraphPartition.evaluate_relabel H hs _ (decide_adj_symm G) _ g.adjacent_symm e hbool w
  have hP (F : ℕ → (C → ℝ) → ℝ) :
      g.degreeProduct F u = ∏ v, F (G.degree v) (w v) := by
    unfold LeafForest.degreeProduct
    simp only [hdeg, u]
    exact Equiv.prod_comp e (fun v => F (G.degree v) (w v))
  have hdeg_iff : (∀ v, g.degree v ≤ 1) ↔ (∀ v, G.degree v ≤ 1) := by
    constructor
    · intro h v
      obtain ⟨i, rfl⟩ := e.surjective v
      simpa only [hdeg] using h i
    · intro h i
      simpa only [hdeg] using h (e i)
  have hedge : g.edgewise (Compatible H) u ↔ ∀ i j, G.Adj i j → Compatible H (w i) (w j) := by
    rw [g.edgewise_iff_adjacent _ (compatible_comm H)]
    constructor
    · intro h i j hij
      obtain ⟨a, rfl⟩ := e.surjective i
      obtain ⟨b, rfl⟩ := e.surjective j
      exact h a b ((he a b).mpr hij)
    · intro h i j hij
      exact h (e i) (e j) ((he i j).mp hij)
  have h := forest_results_full_colors H hn hS hpos g u (fun v => hw (e v))
  simpa only [hZ, hP, hdeg_iff, hedge] using h

set_option maxHeartbeats 800000 in
/-- The local clique factor is bounded by the primal quadratic factor, also
when the full color matrix has zero rows. -/
theorem cliqueFactor_le_primal [Nonempty C] (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hS : H.IsHermitian) (hpos : OnePositiveEigenvalue hS) (d : ℕ) (ℓ : C → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    Clique.factor H (symmetric_entries_of_hermitian hS) d ℓ ≤ primalFactor H d ℓ := by
  let hs := symmetric_entries_of_hermitian hS
  by_cases hd : d = 0
  · subst d
    rw [Clique.factor_zero]
    exact le_of_eq (if_pos rfl).symm
  letI : Nonempty (Active H) := nonempty_active H hn hS hpos
  rw [Clique.factor_restrict H hn hs hd, primalFactor_restrict H hn hs hd]
  have horth := orthogonal_restrict H hn hs (orthogonal_of_one_positive hS hpos)
  have hK (i j : Active H) : 0 ≤ activeMatrix H i j := hn i.1 j.1
  have hKS (i j : Active H) : activeMatrix H i j = activeMatrix H j i := hs i.1 j.1
  have hu (i : Active H) : 0 < restrictVector H ℓ i := hℓ i.1
  rw [primalFactor_eq_dual (activeMatrix H) hK (active_rows H hs) hKS horth d (restrictVector H ℓ) hu]
  exact (local_clique_comparison (activeMatrix H) hK (active_rows H hs) hKS horth d
    (restrictVector H ℓ) hu).1

/-- The complete inequality chain in the paper for strictly positive vertex weights. -/
theorem graph_inequality_chain (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic)
    [Nonempty C] (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j) (hS : H.IsHermitian)
    (hpos : OnePositiveEigenvalue hS) (w : V → C → ℝ) (hw : ∀ v i, 0 < w v i) :
    let hs := symmetric_entries_of_hermitian hS
    ((∏ v, Clique.factor H hs (G.degree v) (w v)) ≤ ∏ v, primalFactor H (G.degree v) (w v)) ∧
    ((∏ v, primalFactor H (G.degree v) (w v)) ≤ graphPartition G H hs w) := by
  dsimp only
  refine ⟨Finset.prod_le_prod (fun v _ => Real.rpow_nonneg (Clique.partition_nonneg H _ hn _ _ (fun i => (hw v i).le)) _)
    (fun v _ => cliqueFactor_le_primal H hn hS hpos _ _ (hw v)), ?_⟩
  exact (graph_original_results G hG H hn hS hpos w hw).1

/-- On the full color set the quadratic factor in degree at least two is
attained by a nonnegative unit-sphere vector. -/
theorem primalFactor_attains_on_sphere [Nonempty C] (H : Matrix C C ℝ)
    (hn : ∀ i j, 0 ≤ H i j) (hS : H.IsHermitian) (hpos : OnePositiveEigenvalue hS)
    {d : ℕ} (hd : 1 < d) (ℓ : C → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    ∃ y : C → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i ^ ((d : ℝ) / ((d : ℝ)-1))) = 1 ∧
      primalFactor H d ℓ =
        (Real.sqrt (H.toBilin' (fun i => ℓ i ^ (1 / (d : ℝ)) * y i)
          (fun i => ℓ i ^ (1 / (d : ℝ)) * y i))) ^ d := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  let q : ℝ := (d : ℝ) / ((d : ℝ)-1)
  have hq : q ≠ 0 := (div_pos (zero_lt_one.trans hd') (sub_pos.mpr hd')).ne'
  let hs := symmetric_entries_of_hermitian hS
  letI : Nonempty (Active H) := nonempty_active H hn hS hpos
  let K := activeMatrix H
  have hK (i j : Active H) : 0 ≤ K i j := hn i.1 j.1
  have hKS (i j : Active H) : K i j = K j i := hs i.1 j.1
  have horth := orthogonal_restrict H hn hs (orthogonal_of_one_positive hS hpos)
  let u := restrictVector H ℓ
  have hu (i : Active H) : 0 < u i := hℓ i.1
  obtain ⟨y, hy, hyq, he⟩ := primal_sphere_optimizer K hK (active_rows H hs) hKS horth hd u hu
  refine ⟨extendVector H y, ?_, ?_, ?_⟩
  · intro i
    unfold extendVector
    split
    · exact hy _
    · exact le_rfl
  · change ∑ i, (extendVector H y i)^q = 1
    rw [sum_active H (fun i => (extendVector H y i)^q)
      (fun i hi => by simp [extendVector, hi, Real.zero_rpow hq])]
    calc
      (∑ i : Active H, (extendVector H y i.1)^q) = ∑ i : Active H, (y i)^q :=
        Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t ^ q)
          (congrFun (restrict_extend H y) i)
      _ = 1 := hyq
  · rw [primalFactor_restrict H hn hs (show d ≠ 0 by omega),
      primalFactor_eq_dual K hK (active_rows H hs) hKS horth d u hu, bilinear_restrict H hn hs]
    have hv : restrictVector H (fun i => ℓ i ^ (1 / (d : ℝ)) * extendVector H y i) =
        fun i : Active H => u i ^ (1 / (d : ℝ)) * y i := by
      funext i
      exact congrArg (fun t => u i ^ (1 / (d : ℝ)) * t) (congrFun (restrict_extend H y) i)
    rw [hv]
    exact he.symm

/-- With an invertible color matrix, compatible edge weights are positive multiples. -/
theorem compatible_iff_proportional_of_isUnit (H : Matrix C C ℝ) (hH : IsUnit H) (x y : C → ℝ) :
    Compatible H x y ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := by
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hH
  constructor
  · rintro ⟨c, hc, he⟩
    refine ⟨c, hc, hinj ?_⟩
    simpa [Matrix.mulVec_smul] using he
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, by simp [Matrix.mulVec_smul]⟩

/-- The degree-one objective is maximized at the all-ones vector in the
nonnegative unit cube, which also lies on its sup-norm sphere. -/
theorem primalFactor_one_eq_maximum (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (ℓ : C → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) :
    IsGreatest
      ((fun y : C → ℝ => Real.sqrt (H.toBilin' (fun i => ℓ i * y i) (fun i => ℓ i * y i))) ''
        Set.Icc (0 : C → ℝ) 1) (primalFactor H 1 ℓ) := by
  change IsGreatest _ (Real.sqrt (H.toBilin' ℓ ℓ))
  refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  apply Real.sqrt_le_sqrt
  simp only [Matrix.toBilin'_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hy0 (i : C) : 0 ≤ y i := hy.1 i
  have hy1 (i : C) : y i ≤ 1 := hy.2 i
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hℓ i) (hy1 i)) (hn i j))
    (mul_le_of_le_one_right (hℓ j) (hy1 j)) (mul_nonneg (hℓ j) (hy0 j)) (mul_nonneg (hℓ i) (hn i j))

section Components

open SimpleGraph

omit [DecidableEq V] in
/-- A graph of maximum degree at most one consists of isolated vertices and single edges. -/
theorem degree_le_one_iff_components (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ v, G.degree v ≤ 1) ↔
      ∀ v, (∀ u, G.Reachable v u → u = v) ∨
        ∃ w, G.Adj v w ∧ ∀ u, G.Reachable v u → u = v ∨ u = w := by
  constructor
  · intro h v
    have unique {x y z : V} (hy : G.Adj x y) (hz : G.Adj x z) : y = z :=
      Finset.card_le_one.mp (h x) y ((G.mem_neighborFinset x y).mpr hy)
        z ((G.mem_neighborFinset x z).mpr hz)
    by_cases hv : ∃ w, G.Adj v w
    · obtain ⟨w, hvw⟩ := hv
      right
      refine ⟨w, hvw, fun u hr => ?_⟩
      have hwk {x y : V} (p : G.Walk x y) (hx : x = v ∨ x = w) :
          y = v ∨ y = w := by
        induction p with
        | nil => exact hx
        | @cons a b z hab p ih =>
          apply ih
          rcases hx with rfl | rfl
          · exact Or.inr (unique hab hvw)
          · exact Or.inl (unique hab hvw.symm)
      obtain ⟨p⟩ := hr
      exact hwk p (.inl rfl)
    · left
      intro u hu
      obtain ⟨p⟩ := hu
      cases p with
      | nil => rfl
      | cons h _ => exact (hv ⟨_, h⟩).elim
  · intro h v
    apply Finset.card_le_one.mpr
    intro u hu w hw
    have hvu := (G.mem_neighborFinset v u).mp hu
    have hvw := (G.mem_neighborFinset v w).mp hw
    have hne {z : V} (hz : G.Adj v z) : z ≠ v := by
      rintro rfl
      exact G.irrefl hz
    rcases h v with h0 | ⟨z, _, hz⟩
    · exact ((hne hvu) (h0 u hvu.reachable)).elim
    · exact ((hz u hvu.reachable).resolve_left (hne hvu)).trans
        ((hz w hvw.reachable).resolve_left (hne hvw)).symm

end Components

end ForestCliqueEquality
