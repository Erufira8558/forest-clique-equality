import ForestCliqueEquality.ActiveFactors
import ForestCliqueEquality.ForestStructure

open scoped BigOperators Matrix

namespace ForestCliqueEquality

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The only correction when inactive colors are removed is the mass at
isolated vertices. -/
noncomputable def isolateRatio (H : Matrix C C ℝ) (d : ℕ) (ℓ : C → ℝ) : ℝ :=
  if d = 0 then (∑ i, ℓ i) / (∑ i : Active H, ℓ i.1) else 1

omit [DecidableEq C] in
private theorem active_sum_pos (H : Matrix C C ℝ) [Nonempty (Active H)]
    (ℓ : C → ℝ) (hℓ : ∀ i : Active H, 0 < ℓ i.1) :
    0 < ∑ i : Active H, ℓ i.1 :=
  Finset.sum_pos (fun i _ => hℓ i) Finset.univ_nonempty

omit [DecidableEq C] in
theorem partition_remove_inactive (H : Matrix C C ℝ) [Nonempty (Active H)]
    (hn : ∀ i j, 0 ≤ H i j) (hs : ∀ i j, H i j = H j i)
    {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ)
    (hw : ∀ v (i : Active H), 0 < w v i.1) :
    g.partition H w = g.degreeProduct (isolateRatio H) w *
      g.partition (activeMatrix H) (fun v => restrictVector H (w v)) := by
  induction g with
  | empty => simp [LeafForest.partition, LeafForest.degreeProduct]
  | @insert n g p ih =>
    cases p with
    | none =>
      have hscale :
          (g.insert none).degreeProduct (isolateRatio H) w =
            isolateRatio H 0 (w 0) * g.degreeProduct (isolateRatio H) (fun v => w v.succ) := by
        unfold LeafForest.degreeProduct
        rw [Fin.prod_univ_succ]
        simp [LeafForest.degree]
      have hpos := active_sum_pos H (w 0) (hw 0)
      rw [hscale, LeafForest.partition, LeafForest.partition, ih _ (fun v => hw v.succ)]
      change _ = ((∑ i, w 0 i) / (∑ i : Active H, w 0 i.1) * _) *
        ((∑ i : Active H, w 0 i.1) * _)
      field_simp [hpos.ne']
    | some p =>
      let W := LeafForest.tailWeights H p w
      have hW : ∀ v (i : Active H), 0 < W v i.1 := by
        intro v i
        by_cases hv : v = p
        · subst v
          have hh := mulVec_pos (activeMatrix H) (fun i j => hn i.1 j.1) (active_rows H hs)
            (x := restrictVector H (w 0)) (hw 0) i
          have he : 0 < ∑ j, H i.1 j * w 0 j := by
            rw [active_row_sum H hn hs]
            exact hh
          simpa [W, LeafForest.tailWeights, LeafForest.absorb] using mul_pos (hw p.succ i) he
        · simpa [W, LeafForest.tailWeights, hv] using hw v.succ i
      have hrestrict :
          (fun v => restrictVector H (W v)) =
            LeafForest.tailWeights (activeMatrix H) p (fun v => restrictVector H (w v)) := by
        funext v i
        by_cases hv : v = p
        · subst v
          simp only [W, LeafForest.tailWeights, if_true, LeafForest.absorb, restrictVector, activeMatrix]
          rw [active_row_sum H hn hs i.1]
        · simp [W, LeafForest.tailWeights, hv]
      have hratio : isolateRatio H (g.degree p) (LeafForest.absorb H (w 0) (w p.succ)) = 1 := by
        unfold isolateRatio
        split
        · have hzero (i : C) (hi : ¬ ∃ j, 0 < H i j) :
              LeafForest.absorb H (w 0) (w p.succ) i = 0 := by
            simp [LeafForest.absorb, zero_row_of_inactive H hn hi]
          rw [sum_active H _ hzero]
          exact div_self (active_sum_pos H _ (by
            intro i
            simpa [W, LeafForest.tailWeights] using hW p i)).ne'
        · rfl
      have hdegreeProduct :
          g.degreeProduct (isolateRatio H) W =
            (g.insert (some p)).degreeProduct (isolateRatio H) w := by
        rw [show W = LeafForest.tailWeights H p w by rfl,
          LeafForest.degreeProduct_tailWeights, LeafForest.degreeProduct_insert_some, hratio]
        simp [isolateRatio]
      rw [LeafForest.partition, LeafForest.partition]
      rw [show LeafForest.tailWeights H p w = W by rfl, ih W hW, hdegreeProduct, hrestrict]

omit [DecidableEq C] in
private theorem product_remove_inactive (H : Matrix C C ℝ) [Nonempty (Active H)]
    (F : ℕ → (C → ℝ) → ℝ) (A : ℕ → (Active H → ℝ) → ℝ)
    (hF : ∀ ℓ, F 0 ℓ = ∑ i, ℓ i) (hA : ∀ ℓ, A 0 ℓ = ∑ i, ℓ i)
    (hR : ∀ d, d ≠ 0 → ∀ ℓ, F d ℓ = A d (restrictVector H ℓ))
    {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ)
    (hw : ∀ v (i : Active H), 0 < w v i.1) :
    g.degreeProduct F w = g.degreeProduct (isolateRatio H) w *
      g.degreeProduct A (fun v => restrictVector H (w v)) := by
  unfold LeafForest.degreeProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hd : g.degree v = 0
  · rw [hd, hF, hA, isolateRatio, if_pos rfl]
    exact (div_mul_cancel₀ _ (active_sum_pos H _ (hw v)).ne').symm
  · rw [hR _ hd, isolateRatio, if_neg hd, one_mul]

omit [DecidableEq C] in
private theorem ratio_product_pos (H : Matrix C C ℝ) [Nonempty C] [Nonempty (Active H)]
    {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ)
    (hw : ∀ v i, 0 < w v i) :
    0 < g.degreeProduct (isolateRatio H) w := by
  refine Finset.prod_pos fun v _ => ?_
  unfold isolateRatio
  split
  · exact div_pos (Finset.sum_pos (fun i _ => hw v i) Finset.univ_nonempty)
      (active_sum_pos H _ (fun i => hw v i.1))
  · exact one_pos

omit [DecidableEq C] in
private theorem edgewise_remove_inactive (H : Matrix C C ℝ)
    (hn : ∀ i j, 0 ≤ H i j) (hs : ∀ i j, H i j = H j i)
    {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ) :
    g.edgewise (Compatible (activeMatrix H)) (fun v => restrictVector H (w v)) ↔
      g.edgewise (Compatible H) w := by
  induction g with
  | empty => rfl
  | @insert n g p ih =>
    cases p with
    | none =>
      simp only [LeafForest.edgewise, and_true]
      exact ih (fun v => w v.succ)
    | some p =>
      exact and_congr (ih (fun v => w v.succ))
        (compatible_restrict_iff H hn hs (w 0) (w p.succ))

/-- Both original conclusions on the full color matrix, including zero rows. -/
theorem forest_results_full_colors (H : Matrix C C ℝ) [Nonempty C]
    (hn : ∀ i j, 0 ≤ H i j) (hS : H.IsHermitian) (hpos : OnePositiveEigenvalue hS)
    {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ) (hw : ∀ v i, 0 < w v i) :
    let hs := symmetric_entries_of_hermitian hS
    (g.degreeProduct (primalFactor H) w ≤ g.partition H w) ∧
    (g.partition H w = g.degreeProduct (Clique.factor H hs) w ↔
      H.rank = 1 ∨ ((∀ v, g.degree v ≤ 1) ∧ g.edgewise (Compatible H) w)) := by
  dsimp only
  let hs := symmetric_entries_of_hermitian hS
  letI : Nonempty (Active H) := nonempty_active H hn hS hpos
  let K := activeMatrix H
  have hK (i j : Active H) : 0 ≤ K i j := hn i.1 j.1
  have hKS (i j : Active H) : K i j = K j i := hs i.1 j.1
  have hO := orthogonal_restrict H hn hs (orthogonal_of_one_positive hS hpos)
  let u (v : Fin n) := restrictVector H (w v)
  have hu (v : Fin n) (i : Active H) : 0 < u v i := hw v i.1
  have hZ := partition_remove_inactive H hn hs g w hu
  have hP :=
    product_remove_inactive H (primalFactor H) (primalFactor K)
      (fun _ => if_pos rfl) (fun _ => if_pos rfl)
      (fun d hd ℓ => primalFactor_restrict H hn hs hd ℓ) g w hu
  have hC :=
    product_remove_inactive H (Clique.factor H hs) (Clique.factor K hKS)
      (Clique.factor_zero H hs) (Clique.factor_zero K hKS)
      (fun d hd ℓ => Clique.factor_restrict H hn hs hd ℓ) g w hu
  have hratio := ratio_product_pos H g w hw
  constructor
  · rw [hZ, hP]
    exact mul_le_mul_of_nonneg_left (forest_primal_bound K hK (active_rows H hs) hKS hO g u hu) hratio.le
  · rw [hZ, hC, mul_right_inj' hratio.ne']
    exact (forest_clique_eq_iff K hK (active_rows H hs) hKS hO g u hu).trans
      (or_congr ((outer_restrict_iff H hn hs).trans (rank_one_iff_outer hS hpos hn).symm)
        (and_congr_right' (edgewise_remove_inactive H hn hs g w)))

end ForestCliqueEquality
