import ForestCliqueEquality.CliqueComparison
import ForestCliqueEquality.ForestStructure
import ForestCliqueEquality.Edge

open scoped BigOperators Matrix

namespace ForestCliqueEquality

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

/-- Projective compatibility of the interaction images of the endpoint weights. -/
def Compatible (H : Matrix C C ℝ) (x y : C → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ H *ᵥ x = c • (H *ᵥ y)

theorem edge_compare (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) (hs : ∀ i j, H i j = H j i)
    (horth : NonposOnOrthogonal H.toBilin')
    (x y : C → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    let K := Real.sqrt (H.toBilin' x x) * Real.sqrt (H.toBilin' y y)
    let E := H.toBilin' y x
    0 < K ∧ K ≤ E ∧ (E = K ↔ Compatible H x y) := by
  dsimp only
  have hxx := quad_pos H hn hrow hx
  have hyy := quad_pos H hn hrow hy
  have hxy : 0 < H.toBilin' y x := by
    rw [Matrix.toBilin'_apply']
    exact Finset.sum_pos (fun i _ => mul_pos (hy i) (mulVec_pos H hn hrow hx i))
      Finset.univ_nonempty
  have hK := mul_pos (Real.sqrt_pos.mpr hxx) (Real.sqrt_pos.mpr hyy)
  have he : (Real.sqrt (H.toBilin' x x) * Real.sqrt (H.toBilin' y y))^2 =
      H.toBilin' y y * H.toBilin' x x := by
    rw [mul_pow, Real.sq_sqrt hxx.le, Real.sq_sqrt hyy.le, mul_comm]
  have hle : Real.sqrt (H.toBilin' x x) * Real.sqrt (H.toBilin' y y) ≤ H.toBilin' y x := by
    apply (sq_le_sq₀ hK.le hxy.le).mp
    rw [he]
    exact sub_nonneg.mp (gram_defect_nonneg H.toBilin' (bilin_symm H hs) horth hyy x)
  refine ⟨hK, hle, ?_⟩
  constructor
  · intro h
    have hsq : (H.toBilin' y x)^2 = H.toBilin' y y * H.toBilin' x x := by rw [h, he]
    exact ⟨_, div_pos hxy hyy,
      (single_edge_eq_iff H hs horth y x hyy).mp hsq⟩
  · rintro ⟨c, _, hc⟩
    have hcy : H.toBilin' y x = c * H.toBilin' y y := by
      have h := congrArg (fun v : C → ℝ => y ⬝ᵥ v) hc
      simpa only [← Matrix.toBilin'_apply', dotProduct_smul, smul_eq_mul]
        using h
    have hprop : H *ᵥ x =
        (H.toBilin' y x / H.toBilin' y y) • (H *ᵥ y) := by
      rw [hcy, mul_div_cancel_right₀ _ hyy.ne']
      exact hc
    have hsq := (single_edge_eq_iff H hs horth y x hyy).mpr hprop
    apply (sq_eq_sq₀ hxy.le hK.le).mp
    exact hsq.trans he.symm

section ForestBound

variable (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j) (hrow : ∀ i, ∃ j, 0 < H i j)
variable (hs : ∀ i j, H i j = H j i) (horth : NonposOnOrthogonal H.toBilin')

include hn hrow horth

theorem forest_clique_bound {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ)
    (hw : ∀ v i, 0 < w v i) :
    g.degreeProduct (Clique.factor H hs) w ≤ g.partition H w := by
  refine le_trans ?_ (forest_dual_bound H hn hrow hs horth g w hw)
  unfold LeafForest.degreeProduct
  exact Finset.prod_le_prod
    (fun v _ => Clique.factor_nonneg H hs hn _ _ fun i => (hw v i).le)
    (fun v _ => (local_clique_comparison H hn hrow hs horth _ _ (hw v)).1)

theorem forest_strict_at_branch {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ)
    (hw : ∀ v i, 0 < w v i) (hnR : ¬ HasOuterFactor H)
    (v : Fin n) (hv : 2 ≤ g.degree v) :
    g.degreeProduct (Clique.factor H hs) w < g.partition H w := by
  refine lt_of_lt_of_le ?_ (forest_dual_bound H hn hrow hs horth g w hw)
  unfold LeafForest.degreeProduct
  rw [LeafForest.product_without _ v, LeafForest.product_without _ v]
  have hpos : 0 < ∏ u ∈ Finset.univ.erase v, dualFactor H (g.degree u) (w u) :=
    Finset.prod_pos (fun u _ => dualFactor_positive H hn hrow hs horth _ _ (hw u))
  have hle : (∏ u ∈ Finset.univ.erase v, Clique.factor H hs (g.degree u) (w u)) ≤
      ∏ u ∈ Finset.univ.erase v, dualFactor H (g.degree u) (w u) :=
    Finset.prod_le_prod
      (fun u _ => Clique.factor_nonneg H hs hn _ _ fun i => (hw u i).le)
      (fun u _ => (local_clique_comparison H hn hrow hs horth _ _ (hw u)).1)
  exact (mul_le_mul_of_nonneg_right hle
    (Clique.factor_nonneg H hs hn _ _ fun i => (hw v i).le)).trans_lt
      (mul_lt_mul_of_pos_left ((local_clique_comparison H hn hrow hs horth _ _ (hw v)).2 hv hnR) hpos)

omit horth in
private theorem factor_positive_small {d : ℕ} (hd : d ≤ 1) (w : C → ℝ)
    (hw : ∀ i, 0 < w i) : 0 < Clique.factor H hs d w := by
  interval_cases d
  · rw [Clique.factor_zero]
    exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  · rw [Clique.factor_one]
    exact Real.sqrt_pos.mpr (quad_pos H hn hrow hw)

/-- On a forest with no branching vertices, the clique lower bound is
attained exactly when every edge has projectively compatible endpoints. -/
theorem forest_matching_eq {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ)
    (hw : ∀ v i, 0 < w v i) (hg : ∀ v, g.degree v ≤ 1) :
    g.partition H w = g.degreeProduct (Clique.factor H hs) w ↔
      g.edgewise (Compatible H) w := by
  induction g with
  | empty => simp [LeafForest.partition, LeafForest.degreeProduct, LeafForest.edgewise]
  | @insert n g p ih =>
    let tail (v : Fin n) := w v.succ
    have ht : ∀ v i, 0 < tail v i := fun v i => hw v.succ i
    have hdeg : ∀ v, g.degree v ≤ 1 := by
      intro v
      have h := hg v.succ
      change g.degree v + (if p = some v then 1 else 0) ≤ 1 at h
      omega
    cases p with
    | none =>
      have hs0 : 0 < ∑ i, w 0 i := Finset.sum_pos (fun i _ => hw 0 i) Finset.univ_nonempty
      rw [LeafForest.partition, LeafForest.degreeProduct, Fin.prod_univ_succ]
      simp only [LeafForest.degree, Fin.cases_zero, Fin.cases_succ, Option.isSome_none,
        Bool.false_eq_true, if_false, Clique.factor_zero, LeafForest.edgewise, and_true]
      rw [mul_right_inj' hs0.ne']
      exact ih tail ht hdeg
    | some p =>
      have hdegP : g.degree p = 0 := by
        have h := hg p.succ
        change g.degree p + (if some p = some p then 1 else 0) ≤ 1 at h
        simpa using h
      let x := w 0
      let y := w p.succ
      let s : ℝ := ∑ i, y i
      let Q := H.toBilin' y x
      let K := Real.sqrt (H.toBilin' x x) * Real.sqrt (H.toBilin' y y)
      let Z := g.partition H tail
      let P := g.degreeProduct (Clique.factor H hs) tail
      have hs0 : 0 < s := Finset.sum_pos (fun i _ => hw p.succ i) Finset.univ_nonempty
      have hupdate : LeafForest.tailWeights H p w =
          Function.update tail p (LeafForest.absorb H x y) := by
        funext v
        by_cases hv : v = p
        · subst v
          simp [LeafForest.tailWeights, x, y]
        · simp [LeafForest.tailWeights, hv, Function.update_of_ne, tail]
      have hZ : (LeafForest.insert g (some p)).partition H w * s = Z * Q := by
        rw [LeafForest.partition, hupdate]
        change g.partition H (Function.update tail p (LeafForest.absorb H x y)) *
          (∑ i, tail p i) = _
        rw [LeafForest.partition_update_isolate H g p hdegP tail]
        rw [show (∑ i, LeafForest.absorb H x y i) = Q by
          rw [show Q = H.toBilin' y x by rfl, Matrix.toBilin'_apply']; rfl]
      have hP : (LeafForest.insert g (some p)).degreeProduct (Clique.factor H hs) w * s = P * K := by
        rw [LeafForest.degreeProduct_insert_some]
        unfold P LeafForest.degreeProduct
        rw [LeafForest.product_without _ p, hdegP]
        simp only [zero_add, Clique.factor_zero, Clique.factor_one, x, y, s, K, tail]
        ring
      have hPK : 0 < P := Finset.prod_pos fun u _ => factor_positive_small H hn hrow hs (hdeg u) _ (ht u)
      have hPZ : P ≤ Z := forest_clique_bound H hn hrow hs horth g tail ht
      have he := edge_compare H hn hrow hs horth x y (hw 0) (hw p.succ)
      change 0 < K ∧ K ≤ Q ∧ (Q = K ↔ Compatible H x y) at he
      have hcombine : Z * Q = P * K ↔ Z = P ∧ Q = K := by
        constructor
        · intro hz
          have hQ : 0 < Q := he.1.trans_le he.2.1
          have h1 : Z = P := by
            apply le_antisymm _ hPZ
            by_contra! h
            have ht1 := mul_lt_mul_of_pos_right h hQ
            have ht2 := mul_le_mul_of_nonneg_left he.2.1 hPK.le
            linarith only [ht1, ht2, hz]
          rw [h1, mul_right_inj' hPK.ne'] at hz
          exact ⟨h1, hz⟩
        · rintro ⟨h1, h2⟩
          rw [h1, h2]
      calc
        _ ↔ Z * Q = P * K := by rw [← hZ, ← hP, mul_left_inj' hs0.ne']
        _ ↔ Z = P ∧ Q = K := hcombine
        _ ↔ (LeafForest.insert g (some p)).edgewise (Compatible H) w :=
          and_congr (ih tail ht hdeg) he.2.2

theorem forest_clique_eq_iff {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ)
    (hw : ∀ v i, 0 < w v i) :
    g.partition H w = g.degreeProduct (Clique.factor H hs) w ↔
      HasOuterFactor H ∨
        ((∀ v, g.degree v ≤ 1) ∧ g.edgewise (Compatible H) w) := by
  constructor
  · intro he
    by_cases hR : HasOuterFactor H
    · exact Or.inl hR
    · have hdeg (v : Fin n) : g.degree v ≤ 1 := by
        by_contra! hv
        exact (ne_of_gt (forest_strict_at_branch H hn hrow hs horth g w hw hR v hv)) he
      exact Or.inr ⟨hdeg, (forest_matching_eq H hn hrow hs horth g w hw hdeg).mp he⟩
  · intro h
    rcases h with ⟨a, ha, hH⟩ | ⟨hdeg, hedge⟩
    · rw [LeafForest.partition_outer_product H a hH]
      unfold LeafForest.degreeProduct
      refine Finset.prod_congr rfl fun v _ => ?_
      exact (Clique.factor_outer H hs a ha hH _ _ fun i => (hw v i).le).symm
    · exact (forest_matching_eq H hn hrow hs horth g w hw hdeg).mpr hedge

end ForestBound

end ForestCliqueEquality
