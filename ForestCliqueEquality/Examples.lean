import ForestCliqueEquality.Continuity
import ForestCliqueEquality.Edge

open scoped BigOperators Matrix

namespace ForestCliqueEquality

private def pathMatrix : Matrix (Fin 2) (Fin 2) ℝ := ![![1,2], ![2,1]]

private theorem path_symm : ∀ i j, pathMatrix i j = pathMatrix j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pathMatrix]

private theorem path_primal_two : primalFactor pathMatrix 2 ![1,1] = 3 := by
  have hv (y : Fin 2 → ℝ) :
      (fun i : Fin 2 => (![1,1] : Fin 2 → ℝ) i ^ (1 / ((2 : ℕ) : ℝ)) * y i) = y := by
    funext i
    fin_cases i <;> simp
  have hQ (y : Fin 2 → ℝ) :
      pathMatrix.toBilin' y y = (y 0)^2 + 4*y 0*y 1 + (y 1)^2 := by
    simp [Matrix.toBilin'_apply, Fin.sum_univ_two, pathMatrix]
    ring
  have hS (y : Fin 2 → ℝ) : (∑ i, y i ^ (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ)-1))) = (y 0)^2 + (y 1)^2 := by
    rw [show (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) = ((2 : ℕ) : ℝ) by norm_num]
    simp only [Real.rpow_natCast, Fin.sum_univ_two]
  have hb : ∀ r ∈ primalTestSet pathMatrix 2 ![1,1], r ≤ 3 := by
    rintro r ⟨y, hy, hyq, hr⟩
    change r = (Real.sqrt (pathMatrix.toBilin' _ _)) ^ 2 at hr
    simp only [hv y, hQ] at hr
    have hn : 0 ≤ (y 0)^2 + 4*y 0*y 1 + (y 1)^2 := by
      nlinarith only [mul_nonneg (hy 0) (hy 1), sq_nonneg (y 0), sq_nonneg (y 1)]
    rw [Real.sq_sqrt hn] at hr
    change (∑ i, y i ^ (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ)-1))) ≤ 1 at hyq
    rw [hS] at hyq
    nlinarith [sq_nonneg (y 0 - y 1)]
  have hm : 3 ∈ primalTestSet pathMatrix 2 ![1,1] := by
    let c := Real.sqrt (1/2)
    have hc : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
    refine ⟨fun _ => c, fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
    · change (∑ _ : Fin 2, c ^ (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ)-1))) ≤ 1
      have h := hS (fun _ => c)
      rw [h]
      linarith
    · change 3 = (Real.sqrt (pathMatrix.toBilin' _ _)) ^ 2
      simp only [hv (fun _ => c), hQ]
      have he : c^2 + 4*c*c + c^2 = 3 := by nlinarith only [hc]
      rw [he, Real.sq_sqrt (by norm_num)]
  change sSup (primalTestSet pathMatrix 2 ![1,1]) = 3
  exact le_antisymm (csSup_le ⟨3, hm⟩ hb) (le_csSup ⟨3, hb⟩ hm)

private theorem path_clique_three : Clique.partition pathMatrix path_symm 3 ![1,1] = 26 := by
  norm_num [Clique.partition_succ, Clique.partition_zero, Fin.sum_univ_two, pathMatrix]

/-- The three numbers in the manuscript's path example, with strict inequalities. -/
theorem samplePath_strict_comparison :
    let w : Fin 3 → Fin 2 → ℝ := ![![1,2], ![1,1], ![1,2]]
    let P := samplePath.degreeProduct (primalFactor pathMatrix) w
    let K := samplePath.degreeProduct (Clique.factor pathMatrix path_symm) w
    samplePath.partition pathMatrix w = 41 ∧ P = 39 ∧
      K = 13 * (26 : ℝ) ^ (1 / (3 : ℝ)) ∧ K < P ∧ P < 41 := by
  dsimp only
  have hd0 : samplePath.degree (0 : Fin 3) = 1 := rfl
  have hd1 : samplePath.degree (1 : Fin 3) = 2 := rfl
  have hd2 : samplePath.degree (2 : Fin 3) = 1 := rfl
  have hQ : pathMatrix.toBilin' (![1,2] : Fin 2 → ℝ) ![1,2] = 13 := by
    norm_num [Matrix.toBilin'_apply, Fin.sum_univ_two, pathMatrix]
  have hP : samplePath.degreeProduct (primalFactor pathMatrix) ![![1,2], ![1,1], ![1,2]] = 39 := by
    simp only [LeafForest.degreeProduct, Fin.prod_univ_three, hd0, hd1, hd2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    rw [path_primal_two]
    norm_num [primalFactor, hQ]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  have hK : samplePath.degreeProduct (Clique.factor pathMatrix path_symm) ![![1,2], ![1,1], ![1,2]] =
      13 * (26 : ℝ) ^ (1 / (3 : ℝ)) := by
    simp only [LeafForest.degreeProduct, Fin.prod_univ_three, hd0, hd1, hd2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Clique.factor_one, hQ]
    have h : Clique.factor pathMatrix path_symm 2 ![1,1] = (26 : ℝ) ^ (1 / (3 : ℝ)) := by
      norm_num [Clique.factor, path_clique_three]
    rw [h]
    change Real.sqrt 13 * (26 : ℝ) ^ (1 / (3 : ℝ)) * Real.sqrt (pathMatrix.toBilin' ![1,2] ![1,2]) = _
    rw [hQ]
    calc
      _ = (Real.sqrt 13)^2 * (26 : ℝ) ^ (1 / (3 : ℝ)) := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num)]
  have hlt : (26 : ℝ) ^ (1 / (3 : ℝ)) < 3 := by
    refine (Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0:ℝ) < 3)).mp ?_
    rw [← Real.rpow_mul (by norm_num), show 1 / (3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
    norm_num [← Real.rpow_natCast]
  refine ⟨samplePath_partition, hP, hK, ?_, by rw [hP]; norm_num⟩
  rw [hP, hK]
  linarith

end ForestCliqueEquality
