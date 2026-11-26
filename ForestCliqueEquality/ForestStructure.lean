import ForestCliqueEquality.Forest

open scoped BigOperators

namespace ForestCliqueEquality.LeafForest

variable {C : Type*} [Fintype C]

/-- All edges obey the specified relation on their endpoint weights. The
arguments are presented in leaf-first order. -/
def edgewise (R : (C → ℝ) → (C → ℝ) → Prop) :
    {n : ℕ} → LeafForest n → (Fin n → C → ℝ) → Prop
  | _, .empty, _ => True
  | _, .insert g p, w =>
    edgewise R g (fun v => w v.succ) ∧
      match p with
      | none => True
      | some u => R (w 0) (w u.succ)

theorem product_without {n : ℕ} (f : Fin n → ℝ) (p : Fin n) :
    (∏ v, f v) = (∏ v ∈ Finset.univ.erase p, f v) * f p :=
  (Finset.prod_erase_mul _ f (Finset.mem_univ p)).symm

omit [Fintype C] in
theorem degreeProduct_insert_some {n : ℕ} (g : LeafForest n) (p : Fin n)
    (F : ℕ → (C → ℝ) → ℝ) (w : Fin (n+1) → C → ℝ) :
    degreeProduct (.insert g (some p)) F w =
      (∏ v ∈ Finset.univ.erase p, F (g.degree v) (w v.succ)) *
        (F 1 (w 0) * F (g.degree p+1) (w p.succ)) := by
  unfold degreeProduct
  rw [Fin.prod_univ_succ, product_without _ p]
  simp only [degree, Fin.cases_zero, Fin.cases_succ, Option.isSome_some, if_true]
  have h :
      (∏ v ∈ Finset.univ.erase p, F (g.degree v + if some p = some v then 1 else 0) (w v.succ)) =
        ∏ v ∈ Finset.univ.erase p, F (g.degree v) (w v.succ) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    have hv' : p ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
    simp [hv']
  rw [h]
  ring

theorem degreeProduct_tailWeights (H : Matrix C C ℝ)
    {n : ℕ} (g : LeafForest n) (p : Fin n)
    (F : ℕ → (C → ℝ) → ℝ) (w : Fin (n+1) → C → ℝ) :
    degreeProduct g F (tailWeights H p w) =
      (∏ v ∈ Finset.univ.erase p, F (g.degree v) (w v.succ)) *
        F (g.degree p) (absorb H (w 0) (w p.succ)) := by
  unfold degreeProduct
  rw [product_without _ p]
  simp only [tailWeights]
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  simp [(Finset.mem_erase.mp hv).1]

/-- Updating an isolated vertex changes only its one-vertex sum. The
identity is written without division, so zero weights are permitted. -/
theorem partition_update_isolate (H : Matrix C C ℝ)
    {n : ℕ} (g : LeafForest n) (p : Fin n) (hp : g.degree p = 0)
    (w : Fin n → C → ℝ) (z : C → ℝ) :
    g.partition H (Function.update w p z) * (∑ i, w p i) =
      g.partition H w * (∑ i, z i) := by
  induction g with
  | empty => exact Fin.elim0 p
  | @insert n g q ih =>
    cases p using Fin.cases with
    | zero =>
      cases q with
      | none =>
        simp only [partition, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
        ring_nf
      | some q => simp [degree] at hp
    | succ p =>
      have hhead : Function.update w p.succ z 0 = w 0 :=
        Function.update_of_ne (Ne.symm (Fin.succ_ne_zero p)) _ _
      have htail : (fun v : Fin n => Function.update w p.succ z v.succ) =
          Function.update (fun v : Fin n => w v.succ) p z := by
        funext v
        by_cases hv : v = p
        · subst v
          simp
        · have hh : v.succ ≠ p.succ := fun he => hv (Fin.succ_inj.mp he)
          simp [Function.update_of_ne hv, Function.update_of_ne hh]
      cases q with
      | none =>
        have hp' : g.degree p = 0 := by simpa [degree] using hp
        simp only [partition, hhead, htail, mul_assoc]
        exact congrArg (fun r : ℝ => (∑ i, w 0 i)*r) (ih p hp' (fun v => w v.succ))
      | some q =>
        have hp' : g.degree p = 0 := by
          change g.degree p + (if some q = some p then 1 else 0) = 0 at hp
          exact by omega
        have hpq : p ≠ q := by
          intro h
          subst q
          simp [degree] at hp
        have hWp : tailWeights H q w p = w p.succ := by simp [tailWeights, hpq]
        have hW : tailWeights H q (Function.update w p.succ z) =
            Function.update (tailWeights H q w) p z := by
          funext v
          by_cases hv : v = p
          · subst v
            simp [tailWeights, hpq]
          · have he :=
              congrFun htail v
            rw [Function.update_of_ne hv] at he
            rw [Function.update_of_ne hv]
            simp only [tailWeights, hhead, he]
        rw [partition, partition, hW, ← hWp]
        exact ih p hp' _

/-- On an outer-product interaction, absorbing a leaf is exactly the
product of the leaf factor and the degree-increased neighbor factor. -/
theorem partition_outer_product (H : Matrix C C ℝ)
    (a : C → ℝ) (h : ∀ i j, H i j = a i * a j)
    {n : ℕ} (g : LeafForest n) (w : Fin n → C → ℝ) :
    g.partition H w = g.degreeProduct (fun d ℓ => objective ℓ a d) w := by
  induction g with
  | empty => simp [partition, degreeProduct]
  | @insert n g p ih =>
    cases p with
    | none =>
      rw [partition, ih]
      unfold degreeProduct
      rw [Fin.prod_univ_succ]
      simp [objective, degree]
    | some p =>
      rw [partition, ih, degreeProduct_tailWeights, degreeProduct_insert_some]
      congr 1
      unfold objective absorb
      have hs (i : C) : ∑ j, H i j * w 0 j = a i * ∑ j, w 0 j * a j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h]
        ring_nf
      simp only [hs, pow_succ]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring_nf

end ForestCliqueEquality.LeafForest
