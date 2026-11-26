import ForestCliqueEquality.Core

open scoped BigOperators

namespace ForestCliqueEquality

/-- A finite simple forest in an order that inserts isolated vertices and leaves.
Indices of previously inserted vertices are shifted by one at each insertion. -/
inductive LeafForest : ℕ → Type
  | empty : LeafForest 0
  | insert {n : ℕ} : LeafForest n → Option (Fin n) → LeafForest (n+1)

namespace LeafForest

def degree : {n : ℕ} → LeafForest n → Fin n → ℕ
  | _, .empty => Fin.elim0
  | _, .insert g p =>
    Fin.cases (if p.isSome then 1 else 0)
      (fun v => g.degree v + if p = some v then 1 else 0)

variable {ι : Type*} [Fintype ι]

/-- Integrate out a leaf of weight vector $x$ from the weight vector $\ell$
at its unique neighbor. -/
def absorb (H : Matrix ι ι ℝ) (x ℓ : ι → ℝ) : ι → ℝ :=
  fun i => ℓ i * ∑ j, H i j * x j

def tailWeights (H : Matrix ι ι ℝ) {n : ℕ} (p : Fin n)
    (w : Fin (n+1) → ι → ℝ) : Fin n → ι → ℝ :=
  fun v => if v = p then absorb H (w 0) (w v.succ) else w v.succ

/-- The partition function computed by summing out each exposed leaf. -/
def partition (H : Matrix ι ι ℝ) :
    {n : ℕ} → LeafForest n → (Fin n → ι → ℝ) → ℝ
  | _, .empty, _ => 1
  | _, .insert g none, w => (∑ i, w 0 i) * partition H g (fun v => w v.succ)
  | _, .insert g (some p), w => partition H g (tailWeights H p w)

def degreeProduct {n : ℕ} (g : LeafForest n) (A : ℕ → (ι → ℝ) → ℝ)
    (w : Fin n → ι → ℝ) : ℝ :=
  ∏ v, A (g.degree v) (w v)

/-- The product lower bound follows from the single-neighbor comparison. -/
theorem lower_bound_of_leaf (H : Matrix ι ι ℝ)
    (hH : ∀ x : ι → ℝ, (∀ i, 0 < x i) → ∀ i, 0 < ∑ j, H i j * x j)
    (A : ℕ → (ι → ℝ) → ℝ)
    (hzero : ∀ ℓ, A 0 ℓ = ∑ i, ℓ i)
    (hnonneg : ∀ d ℓ, (∀ i, 0 < ℓ i) → 0 ≤ A d ℓ)
    (hleaf : ∀ d x ℓ, (∀ i, 0 < x i) → (∀ i, 0 < ℓ i) →
      A 1 x * A (d+1) ℓ ≤ A d (absorb H x ℓ))
    {n : ℕ} (g : LeafForest n) (w : Fin n → ι → ℝ)
    (hw : ∀ v i, 0 < w v i) :
    g.degreeProduct A w ≤ g.partition H w := by
  induction g with
  | empty => simp [degreeProduct, partition]
  | @insert n g p ih =>
    cases p with
    | none =>
      simpa [degreeProduct, partition, degree, Fin.prod_univ_succ, hzero] using
        mul_le_mul_of_nonneg_left
          (ih (fun v => w v.succ) (fun v => hw v.succ))
          (Finset.sum_nonneg fun i _ => (hw 0 i).le)
    | some p =>
      let rest := ∏ v ∈ Finset.univ.erase p, A (g.degree v) (w v.succ)
      have hr : 0 ≤ rest := Finset.prod_nonneg fun v _ => hnonneg _ _ (hw v.succ)
      have hsplit (f : Fin n → ℝ) :
          (∏ v, f v) = (∏ v ∈ Finset.univ.erase p, f v) * f p :=
        (Finset.prod_erase_mul _ f (Finset.mem_univ p)).symm
      have htail :
          degreeProduct g A (tailWeights H p w) =
            rest * A (g.degree p) (absorb H (w 0) (w p.succ)) := by
        unfold degreeProduct
        rw [hsplit]
        simp only [tailWeights]
        congr 1
        apply Finset.prod_congr rfl
        intro v hv
        simp [(Finset.mem_erase.mp hv).1]
      have hfull :
          degreeProduct (.insert g (some p)) A w =
            rest * (A 1 (w 0) * A (g.degree p+1) (w p.succ)) := by
        unfold degreeProduct
        rw [Fin.prod_univ_succ, hsplit]
        simp only [degree, Fin.cases_zero, Fin.cases_succ, Option.isSome_some, if_true]
        have hh :
            (∏ v ∈ Finset.univ.erase p, A (g.degree v + if some p = some v then 1 else 0) (w v.succ)) = rest := by
          apply Finset.prod_congr rfl
          intro v hv
          have hv' : p ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
          simp [hv']
        rw [hh]
        ring
      have hwp : ∀ v i, 0 < tailWeights H p w v i := by
        intro v i
        by_cases hv : v = p
        · simpa [tailWeights, hv, absorb] using mul_pos (hw v.succ i) (hH _ (hw 0) i)
        · simpa [tailWeights, hv] using hw v.succ i
      rw [hfull, partition]
      refine (mul_le_mul_of_nonneg_left (hleaf (g.degree p) (w 0) (w p.succ) (hw 0) (hw p.succ)) hr).trans ?_
      rw [← htail]
      exact ih _ hwp

end LeafForest

end ForestCliqueEquality
