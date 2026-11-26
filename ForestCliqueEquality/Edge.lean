import ForestCliqueEquality.DualBound

open scoped Matrix

namespace ForestCliqueEquality

theorem single_edge_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (hsym : ∀ i j, H i j = H j i) (horth : NonposOnOrthogonal H.toBilin')
    (x y : ι → ℝ) (hx : 0 < H.toBilin' x x) :
    (H.toBilin' x y)^2 = H.toBilin' x x * H.toBilin' y y ↔
      H *ᵥ y = (H.toBilin' x y / H.toBilin' x x) • (H *ᵥ x) := by
  let c := H.toBilin' x y / H.toBilin' x x
  rw [gram_eq_iff H.toBilin' (bilin_symm H hsym) horth hx y]
  constructor
  · intro h
    funext i
    have heval (u : ι → ℝ) : H.toBilin' u (Pi.single i 1) = (H *ᵥ u) i := by
      rw [bilin_symm H hsym u (Pi.single i 1), Matrix.toBilin'_apply', single_dotProduct,
        one_mul]
    have hi := h (Pi.single i 1)
    rw [heval y, heval x] at hi
    exact hi
  · intro h z
    change H.toBilin' y z = c * H.toBilin' x z
    calc
      H.toBilin' y z = z ⬝ᵥ (H *ᵥ y) := (bilin_symm H hsym y z).trans (Matrix.toBilin'_apply' H z y)
      _ = z ⬝ᵥ (c • (H *ᵥ x)) := congrArg (fun v => z ⬝ᵥ v) h
      _ = c * H.toBilin' x z := by
        rw [dotProduct_smul, smul_eq_mul, ← Matrix.toBilin'_apply', bilin_symm H hsym z x]

/-- The paper's singular three-color example has the same image at both ends. -/
theorem singular_example_images :
    ![![1,1,2], ![1,1,2], ![2,2,1]] *ᵥ (![1,3,2] : Fin 3 → ℝ) =
      ![![1,1,2], ![1,1,2], ![2,2,1]] *ᵥ (![2,2,2] : Fin 3 → ℝ) := by
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The three-vertex path with edge weights from Section 5. -/
def samplePath : LeafForest 3 :=
  .insert (.insert (.insert .empty none) (some 0)) (some 0)

/-- Direct partition-function evaluation for the weighted path. -/
theorem samplePath_partition :
    samplePath.partition (![![1,2], ![2,1]] : Matrix (Fin 2) (Fin 2) ℝ)
      ![![1,2], ![1,1], ![1,2]] = 41 := by
  norm_num [samplePath, LeafForest.partition, LeafForest.tailWeights, LeafForest.absorb,
    Fin.sum_univ_succ, Fin.succ]

end ForestCliqueEquality
