import ForestCliqueEquality.Theorems
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped BigOperators Topology

namespace ForestCliqueEquality

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
theorem graphPartition_continuous (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i) :
    Continuous (graphPartition G H hs) := by
  unfold graphPartition GraphPartition.evaluate
  fun_prop

omit [DecidableEq C] in
theorem cliqueFactor_continuous (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i) (d : ℕ) :
    Continuous (Clique.factor H hs d) := by
  unfold Clique.factor
  refine (Real.continuous_rpow_const (by positivity)).comp ?_
  unfold Clique.partition Clique.mixed
  fun_prop

/-- The quadratic factor is continuous in the color weights. -/
theorem primalFactor_continuous (H : Matrix C C ℝ) (d : ℕ) :
    Continuous (primalFactor H d) := by
  by_cases h0 : d = 0
  · subst d
    change Continuous (fun ℓ : C → ℝ => ∑ i, ℓ i)
    fun_prop
  by_cases h1 : d = 1
  · subst d
    change Continuous (fun ℓ : C → ℝ => Real.sqrt (H.toBilin' ℓ ℓ))
    simp only [Matrix.toBilin'_apply]
    fun_prop
  have hd : 1 < d := by omega
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  let q := (d : ℝ) / ((d : ℝ)-1)
  have hq : 0 < q := div_pos (zero_lt_one.trans hd') (sub_pos.mpr hd')
  let K : Set (C → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i^q ≤ 1}
  let f (ℓ y : C → ℝ) : ℝ :=
    (Real.sqrt (H.toBilin' (fun i => ℓ i ^ (1 / (d : ℝ)) * y i)
      (fun i => ℓ i ^ (1 / (d : ℝ)) * y i))) ^ d
  have hclosed : IsClosed K := by
    change IsClosed (Set.Ici (0 : C → ℝ) ∩ {y : C → ℝ | ∑ i, y i^q ≤ 1})
    refine isClosed_Ici.inter (isClosed_le ?_ continuous_const)
    exact continuous_finset_sum _ fun i _ =>
      (Real.continuous_rpow_const hq.le).comp (continuous_apply i)
  have hK : IsCompact K := by
    refine (isCompact_Icc (a := (0 : C → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
    intro y hy
    change (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1)
    refine ⟨hy.1, fun i => (Real.rpow_le_rpow_iff (hy.1 i) zero_le_one hq).mp ?_⟩
    rw [Real.one_rpow]
    exact (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hy.1 j) q) (Finset.mem_univ i)).trans hy.2
  have hf : Continuous (Function.uncurry f) := by
    have hi (i : C) : Continuous (fun p : (C → ℝ) × (C → ℝ) =>
        (p.1 i) ^ (1 / (d : ℝ)) * p.2 i) :=
      ((Real.continuous_rpow_const (by positivity)).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply i).comp continuous_snd)
    simp only [f, Matrix.toBilin'_apply]
    fun_prop
  have hset (ℓ : C → ℝ) : primalTestSet H d ℓ = f ℓ '' K := by
    ext r
    exact ⟨fun ⟨y, hy, hyq, hr⟩ => ⟨y, ⟨hy, hyq⟩, hr.symm⟩,
      fun ⟨y, hy, hr⟩ => ⟨y, hy.1, hy.2, hr.symm⟩⟩
  have he : Continuous (fun ℓ => sSup (f ℓ '' K)) := hK.continuous_sSup (f := f) hf
  convert he using 1
  funext ℓ
  rw [primalFactor, if_neg h0, if_neg h1, hset]

/-- Both inequalities extend to nonnegative weights by continuity. -/
theorem graph_inequality_chain_nonnegative (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsAcyclic) [Nonempty C] (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hS : H.IsHermitian) (hpos : OnePositiveEigenvalue hS) (w : V → C → ℝ)
    (hw : ∀ v i, 0 ≤ w v i) :
    let hs := symmetric_entries_of_hermitian hS
    ((∏ v, Clique.factor H hs (G.degree v) (w v)) ≤ ∏ v, primalFactor H (G.degree v) (w v)) ∧
    ((∏ v, primalFactor H (G.degree v) (w v)) ≤ graphPartition G H hs w) := by
  dsimp only
  let hs := symmetric_entries_of_hermitian hS
  let p (w : V → C → ℝ) := ∏ v, primalFactor H (G.degree v) (w v)
  let c (w : V → C → ℝ) := ∏ v, Clique.factor H hs (G.degree v) (w v)
  have hp : Continuous p := continuous_finset_prod _ fun v _ =>
    (primalFactor_continuous H (G.degree v)).comp (continuous_apply v)
  have hc : Continuous c := continuous_finset_prod _ fun v _ =>
    (cliqueFactor_continuous H hs (G.degree v)).comp (continuous_apply v)
  have hz := graphPartition_continuous G H hs
  let W (t : ℝ) (v : V) (i : C) := w v i + t
  have hw0 : W 0 = w := by ext; simp [W]
  have hW : Continuous W := by unfold W; fun_prop
  have ht : Filter.Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    rw [← hw0]
    exact (hW.continuousAt (x := 0)).continuousWithinAt
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), c (W t) ≤ p (W t) ∧ p (W t) ≤ graphPartition G H hs (W t) := by
    filter_upwards [self_mem_nhdsWithin] with t h
    exact graph_inequality_chain G hG H hn hS hpos (W t) (fun v i => add_pos_of_nonneg_of_pos (hw v i) h)
  exact ⟨le_of_tendsto_of_tendsto ((hc.tendsto w).comp ht) ((hp.tendsto w).comp ht) (he.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto ((hp.tendsto w).comp ht) ((hz.tendsto w).comp ht) (he.mono fun _ h => h.2)⟩

end ForestCliqueEquality
