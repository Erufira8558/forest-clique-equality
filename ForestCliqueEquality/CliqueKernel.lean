import ForestCliqueEquality.Primal
import Mathlib.Data.Finset.Sym

open scoped BigOperators

namespace ForestCliqueEquality.Clique

variable {C V U : Type*}

/-- An unordered edge contributes one factor. Diagonal pairs are ignored. -/
noncomputable def edgeFactor [DecidableEq V] (H : Matrix C C ℝ)
    (hs : ∀ i j, H i j = H j i) (x : V → C) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => if i = j then 1 else H (x i) (x j), by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [h, Ne.symm h, hs (x i) (x j)]⟩

@[simp] theorem edgeFactor_mk [DecidableEq V] (H : Matrix C C ℝ)
    (hs : ∀ i j, H i j = H j i) (x : V → C) (i j : V) :
    edgeFactor H hs x s(i,j) = if i = j then 1 else H (x i) (x j) := rfl

noncomputable def edgeProduct [DecidableEq V] (H : Matrix C C ℝ)
    (hs : ∀ i j, H i j = H j i) (s : Finset V) (x : V → C) : ℝ :=
  ∏ e ∈ s.sym2, edgeFactor H hs x e

theorem edgeProduct_map [DecidableEq V] [DecidableEq U]
    (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (e : U ↪ V) (s : Finset U) (x : V → C) :
    edgeProduct H hs (s.map e) x = edgeProduct H hs s (x ∘ e) := by
  rw [edgeProduct, Finset.sym2_map, Finset.prod_map, edgeProduct]
  refine Finset.prod_congr rfl fun p _ => ?_
  induction p using Sym2.inductionOn with
  | _ i j =>
    simp [Function.comp_def, e.injective.eq_iff,
      show (Function.Embedding.sym2Map e) s(i,j) = s(e i,e j) from rfl]

theorem edgeProduct_cons [DecidableEq V] (H : Matrix C C ℝ)
    (hs : ∀ i j, H i j = H j i) (s : Finset V) (v : V) (hv : v ∉ s) (x : V → C) :
    edgeProduct H hs (s.cons v hv) x =
      (∏ u ∈ s, H (x v) (x u)) * edgeProduct H hs s x := by
  have hp : (∏ u ∈ s, edgeFactor H hs x s(v,u)) = ∏ u ∈ s, H (x v) (x u) := by
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [edgeFactor_mk, if_neg (Ne.symm (ne_of_mem_of_not_mem hu hv))]
  unfold edgeProduct
  rw [Finset.sym2_cons, Finset.prod_disjUnion, Finset.prod_map, Finset.prod_cons]
  change (edgeFactor H hs x s(v,v) * ∏ u ∈ s, edgeFactor H hs x s(v,u)) * _ = _
  rw [hp, edgeFactor_mk, if_pos rfl, one_mul]

theorem edgeProduct_nonneg [DecidableEq V]
    (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i) (hn : ∀ i j, 0 ≤ H i j)
    (s : Finset V) (x : V → C) : 0 ≤ edgeProduct H hs s x := by
  refine Finset.prod_nonneg fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [edgeFactor_mk]
    split <;> first | exact zero_le_one | exact hn _ _

noncomputable def interaction (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    {n : ℕ} (x : Fin n → C) : ℝ :=
  edgeProduct H hs Finset.univ x

theorem interaction_succ (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    {n : ℕ} (x : Fin (n+1) → C) :
    interaction H hs x =
      (∏ i : Fin n, H (x 0) (x i.succ)) * interaction H hs (fun i => x i.succ) := by
  have h0 : (0 : Fin (n+1)) ∉ (Finset.univ : Finset (Fin n)).map (Fin.succEmb n) := by simp
  have huniv :
      (Finset.univ : Finset (Fin (n+1))) =
        ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)).cons 0 h0 := by
    ext i
    cases i using Fin.cases <;> simp
  unfold interaction
  conv_lhs => rw [huniv]
  rw [edgeProduct_cons, edgeProduct_map, Finset.prod_map]
  rfl

theorem interaction_perm (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Fin n → C) :
    interaction H hs (x ∘ e) = interaction H hs x := by
  unfold interaction
  calc
    edgeProduct H hs Finset.univ (x ∘ e) =
        edgeProduct H hs ((Finset.univ : Finset (Fin n)).map e.toEmbedding) x :=
      (edgeProduct_map H hs e.toEmbedding _ x).symm
    _ = _ := by rw [Finset.map_univ_equiv]

variable [Fintype C]

/-- A complete-graph partition function with a separate weight at each position. -/
noncomputable def mixed (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    {n : ℕ} (w : Fin n → C → ℝ) : ℝ :=
  ∑ x : Fin n → C, (∏ i, w i (x i)) * interaction H hs x

noncomputable def partition (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (n : ℕ) (w : C → ℝ) : ℝ :=
  mixed H hs (fun _ : Fin n => w)

theorem mixed_succ (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    {n : ℕ} (w : Fin (n+1) → C → ℝ) :
    mixed H hs w = ∑ c : C, w 0 c * mixed H hs (fun i : Fin n => fun b => w i.succ b * H c b) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => C)
  unfold mixed
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [e, Fin.consEquiv_apply, interaction_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.prod_univ_succ, Finset.prod_mul_distrib]
  ring

theorem mixed_perm (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Fin n → C → ℝ) :
    mixed H hs (w ∘ e) = mixed H hs w := by
  let E : (Fin n → C) ≃ (Fin n → C) :=
    ⟨fun x => x ∘ e, fun x => x ∘ e.symm,
      fun x => funext fun i => by simp [Function.comp_def],
      fun x => funext fun i => by simp [Function.comp_def]⟩
  unfold mixed
  rw [← E.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ((∏ i, w (e i) (x (e i))) * interaction H hs (x ∘ e)) = _
  rw [interaction_perm]
  exact congrArg (fun r : ℝ => r * interaction H hs x) (Equiv.prod_comp e (fun i => w i (x i)))

theorem partition_succ (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (n : ℕ) (w : C → ℝ) :
    partition H hs (n+1) w =
      ∑ c : C, w c * partition H hs n (fun b => w b * H c b) :=
  mixed_succ H hs _

theorem partition_zero (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (w : C → ℝ) : partition H hs 0 w = 1 := by
  simp [partition, mixed, interaction, edgeProduct]

theorem partition_one (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (w : C → ℝ) : partition H hs 1 w = ∑ i, w i := by
  rw [show (1 : ℕ) = 0+1 by rfl, partition_succ]
  simp [partition_zero]

theorem partition_two [DecidableEq C] (H : Matrix C C ℝ)
    (hs : ∀ i j, H i j = H j i) (w : C → ℝ) :
    partition H hs 2 w = H.toBilin' w w := by
  rw [show (2 : ℕ) = 1+1 by rfl, partition_succ, Matrix.toBilin'_apply]
  simp only [partition_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem partition_nonneg (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (hn : ∀ i j, 0 ≤ H i j) (n : ℕ) (w : C → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ partition H hs n w :=
  Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hw (x i))
      (edgeProduct_nonneg H hs hn _ x)

theorem partition_scale (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (n : ℕ) (w : C → ℝ) (r : ℝ) :
    partition H hs n (fun i => r * w i) = r^n * partition H hs n w := by
  unfold partition mixed
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum, mul_assoc]

end ForestCliqueEquality.Clique
