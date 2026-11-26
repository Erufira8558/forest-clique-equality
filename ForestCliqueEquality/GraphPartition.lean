import ForestCliqueEquality.Encoding
import ForestCliqueEquality.CliqueKernel

open scoped BigOperators

namespace ForestCliqueEquality.GraphPartition

variable {V U C : Type*}

def maskedMatrix (H : Matrix C C ℝ) (A : V → V → Bool) (x : V → C) : Matrix V V ℝ :=
  fun i j => if A i j then H (x i) (x j) else 1

private theorem maskedMatrix_symm (H : Matrix C C ℝ) (hH : ∀ i j, H i j = H j i)
    (A : V → V → Bool) (hA : ∀ i j, A i j = A j i) (x : V → C) :
    ∀ i j, maskedMatrix H A x i j = maskedMatrix H A x j i := by
  intro i j
  unfold maskedMatrix
  rw [hA i j, hH (x i) (x j)]

/-- The product over the unordered adjacent pairs. Nonedges contribute one. -/
noncomputable def kernelOn [DecidableEq V] (H : Matrix C C ℝ)
    (hH : ∀ i j, H i j = H j i) (A : V → V → Bool) (hA : ∀ i j, A i j = A j i)
    (s : Finset V) (x : V → C) : ℝ :=
  Clique.edgeProduct (maskedMatrix H A x) (maskedMatrix_symm H hH A hA x) s id

theorem kernelOn_map [DecidableEq V] [DecidableEq U] (H : Matrix C C ℝ)
    (hH : ∀ i j, H i j = H j i)
    (A : V → V → Bool) (hA : ∀ i j, A i j = A j i)
    (B : U → U → Bool) (hB : ∀ i j, B i j = B j i)
    (e : U ↪ V) (he : ∀ i j, B i j = A (e i) (e j))
    (s : Finset U) (x : V → C) :
    kernelOn H hH A hA (s.map e) x = kernelOn H hH B hB s (x ∘ e) := by
  unfold kernelOn
  rw [Clique.edgeProduct_map]
  unfold Clique.edgeProduct
  refine Finset.prod_congr rfl fun q _ => ?_
  induction q using Sym2.inductionOn with
  | _ i j =>
    simp only [Clique.edgeFactor_mk, maskedMatrix, Function.comp_apply, id_eq, he]

theorem kernel_succ (H : Matrix C C ℝ) (hH : ∀ i j, H i j = H j i)
    {n : ℕ} (A : Fin (n+1) → Fin (n+1) → Bool) (hA : ∀ i j, A i j = A j i)
    (B : Fin n → Fin n → Bool) (hB : ∀ i j, B i j = B j i)
    (hAB : ∀ i j, B i j = A i.succ j.succ) (x : Fin (n+1) → C) :
    kernelOn H hH A hA Finset.univ x =
      (∏ i : Fin n, if A 0 i.succ then H (x 0) (x i.succ) else 1) *
        kernelOn H hH B hB Finset.univ (fun i : Fin n => x i.succ) := by
  have h0 : (0 : Fin (n+1)) ∉ (Finset.univ : Finset (Fin n)).map (Fin.succEmb n) := by simp
  have hu : (Finset.univ : Finset (Fin (n+1))) =
      ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)).cons 0 h0 := by
    ext i
    cases i using Fin.cases <;> simp
  conv_lhs => rw [hu]
  unfold kernelOn
  rw [Clique.edgeProduct_cons, Finset.prod_map]
  change (∏ i : Fin n, if A 0 i.succ then H (x 0) (x i.succ) else 1) * _ = _
  congr 1
  exact kernelOn_map H hH A hA B hB (Fin.succEmb n) hAB Finset.univ x

variable [Fintype C]

/-- The graph partition function is the weighted sum over all vertex colorings. -/
noncomputable def evaluate [Fintype V] [DecidableEq V]
    (H : Matrix C C ℝ) (hH : ∀ i j, H i j = H j i)
    (A : V → V → Bool) (hA : ∀ i j, A i j = A j i) (w : V → C → ℝ) : ℝ :=
  ∑ x : V → C, (∏ i, w i (x i)) * kernelOn H hH A hA Finset.univ x

theorem evaluate_relabel [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (H : Matrix C C ℝ) (hH : ∀ i j, H i j = H j i)
    (A : V → V → Bool) (hA : ∀ i j, A i j = A j i)
    (B : U → U → Bool) (hB : ∀ i j, B i j = B j i)
    (e : U ≃ V) (he : ∀ i j, B i j = A (e i) (e j)) (w : V → C → ℝ) :
    evaluate H hH B hB (fun u => w (e u)) = evaluate H hH A hA w := by
  let E : (V → C) ≃ (U → C) :=
    ⟨fun x => x ∘ e, fun x => x ∘ e.symm,
      fun x => funext fun i => by simp [Function.comp_def],
      fun x => funext fun i => by simp [Function.comp_def]⟩
  unfold evaluate
  conv_lhs => rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∏ i, w (e i) (x (e i))) * kernelOn H hH B hB Finset.univ (x ∘ e) = _
  have hk := kernelOn_map H hH A hA B hB e.toEmbedding he
    (Finset.univ : Finset U) x
  rw [Finset.map_univ_equiv] at hk
  change kernelOn H hH A hA Finset.univ x = kernelOn H hH B hB Finset.univ (x ∘ e) at hk
  rw [← hk]
  exact congrArg (fun r : ℝ => r * kernelOn H hH A hA Finset.univ x)
    (Equiv.prod_comp e (fun i => w i (x i)))

private theorem evaluate_leaf_split (H : Matrix C C ℝ) (hH : ∀ i j, H i j = H j i)
    {n : ℕ} (g : LeafForest n) (p : Option (Fin n)) (w : Fin (n+1) → C → ℝ) :
    evaluate H hH (g.insert p).adjacent (g.insert p).adjacent_symm w =
      ∑ x : Fin n → C, ((∏ i, w i.succ (x i)) * kernelOn H hH g.adjacent g.adjacent_symm Finset.univ x) *
        ∑ c : C, w 0 c * ∏ i : Fin n, if p == some i then H c (x i) else 1 := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => C)
  unfold evaluate
  rw [← e.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [kernel_succ H hH _ _ g.adjacent g.adjacent_symm (by intros; rfl)]
  simp only [LeafForest.adjacent_head_tail]
  change (w 0 c * (∏ i, w i.succ (x i))) *
      ((∏ i : Fin n, if p == some i then H c (x i) else 1) *
        kernelOn H hH g.adjacent g.adjacent_symm Finset.univ x) = _
  ring

theorem evaluate_leafForest (H : Matrix C C ℝ) (hH : ∀ i j, H i j = H j i)
    {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ) :
    evaluate H hH g.adjacent g.adjacent_symm w = g.partition H w := by
  induction g with
  | empty =>
    simp [evaluate, kernelOn, Clique.edgeProduct, LeafForest.partition]
  | @insert n g p ih =>
    rw [evaluate_leaf_split]
    cases p with
    | none =>
      rw [LeafForest.partition, ← ih (fun v => w v.succ)]
      simp only [reduceBEq, Bool.false_eq_true, if_false, Finset.prod_const_one, mul_one]
      rw [evaluate, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    | some p =>
      rw [LeafForest.partition, ← ih (LeafForest.tailWeights H p w)]
      unfold evaluate
      refine Finset.sum_congr rfl fun x _ => ?_
      have hedge (c : C) :
          (∏ i : Fin n, if some p == some i then H c (x i) else 1) = H c (x p) := by
        rw [Finset.prod_eq_single p]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · simp
      have hsum : (∑ c : C, w 0 c * H c (x p)) = ∑ j, H (x p) j * w 0 j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hH j (x p), mul_comm]
      simp only [hedge, hsum]
      rw [LeafForest.product_without _ p, LeafForest.product_without _ p]
      have hprod :
          (∏ i ∈ Finset.univ.erase p, LeafForest.tailWeights H p w i (x i)) =
            ∏ i ∈ Finset.univ.erase p, w i.succ (x i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [LeafForest.tailWeights, (Finset.mem_erase.mp hi).1]
      rw [hprod]
      simp only [LeafForest.tailWeights, if_true, LeafForest.absorb]
      ring

end ForestCliqueEquality.GraphPartition
