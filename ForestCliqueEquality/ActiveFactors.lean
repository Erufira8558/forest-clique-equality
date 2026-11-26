import ForestCliqueEquality.ActiveColors

open scoped BigOperators

namespace ForestCliqueEquality

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem primal_testSet_restrict (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) {d : ℕ} (hd : 1 < d) (ℓ : C → ℝ) :
    primalTestSet H d ℓ = primalTestSet (activeMatrix H) d (restrictVector H ℓ) := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  let q : ℝ := (d : ℝ) / ((d : ℝ)-1)
  have hq : q ≠ 0 := (div_pos (zero_lt_one.trans hd') (sub_pos.mpr hd')).ne'
  ext r
  constructor
  · rintro ⟨y, hy, hyp, hr⟩
    refine ⟨restrictVector H y, fun i => hy i.1, ?_, ?_⟩
    · exact (sum_active_le H (fun i => (y i)^q) (fun i => Real.rpow_nonneg (hy i) _)).trans hyp
    · rw [hr, bilinear_restrict H hn hs]
      rfl
  · rintro ⟨y, hy, hyp, hr⟩
    refine ⟨extendVector H y, ?_, ?_, ?_⟩
    · intro i
      unfold extendVector
      split
      · exact hy _
      · exact le_rfl
    · change ∑ i, (extendVector H y i)^q ≤ 1
      rw [sum_active H (fun i => (extendVector H y i)^q)
        (fun i hi => by simp [extendVector, hi, Real.zero_rpow hq])]
      calc
        (∑ i : Active H, (extendVector H y i.1)^q) = ∑ i : Active H, (y i)^q :=
          Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t ^ q)
            (congrFun (restrict_extend H y) i)
        _ ≤ 1 := hyp
    · conv_rhs => rw [bilinear_restrict H hn hs]
      have hv : restrictVector H (fun i => ℓ i ^ (1 / (d : ℝ)) * extendVector H y i) =
          fun i : Active H => (restrictVector H ℓ i) ^ (1 / (d : ℝ)) * y i := by
        funext i
        simp [restrictVector, extendVector, i.2]
      rw [hv]
      exact hr

theorem primalFactor_restrict (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) {d : ℕ} (hd : d ≠ 0) (ℓ : C → ℝ) :
    primalFactor H d ℓ = primalFactor (activeMatrix H) d (restrictVector H ℓ) := by
  by_cases h1 : d = 1
  · simp only [primalFactor, if_neg hd, if_pos h1, bilinear_restrict H hn hs]
  · have h2 : 1 < d := by omega
    simp only [primalFactor, if_neg hd, if_neg h1, primal_testSet_restrict H hn hs h2]

namespace Clique

omit [Fintype C] [DecidableEq C] in
private theorem positive_size_zero_weights [Fintype C] (M : Matrix C C ℝ)
    (hs : ∀ i j, M i j = M j i) (k : ℕ) (hk : k ≠ 0) :
    partition M hs k (fun _ => 0) = 0 := by
  have h := partition_scale M hs k (fun _ => 0) 0
  simpa [zero_pow hk] using h

omit [DecidableEq C] in
theorem partition_restrict (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) (k : ℕ) (ℓ : C → ℝ)
    (hk : 2 ≤ k ∨ ∀ i, (¬ ∃ j, 0 < H i j) → ℓ i = 0) :
    partition H hs k ℓ =
      partition (activeMatrix H) (fun i j => hs i.1 j.1) k (restrictVector H ℓ) := by
  induction k generalizing ℓ with
  | zero => simp [partition_zero]
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      rw [partition_one, partition_one]
      exact sum_active H ℓ (hk.resolve_left (by omega))
    · rw [partition_succ, partition_succ]
      have hzero (i : C) (hi : ¬ ∃ j, 0 < H i j) :
          ℓ i * partition H hs k (fun b => ℓ b * H i b) = 0 := by
        simp only [zero_row_of_inactive H hn hi, mul_zero]
        rw [positive_size_zero_weights H hs k h0, mul_zero]
      rw [sum_active H _ hzero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv (b : C) (hb : ¬ ∃ j, 0 < H b j) : ℓ b * H i.1 b = 0 := by
        rw [hs i.1 b, zero_row_of_inactive H hn hb, mul_zero]
      rw [ih (fun b => ℓ b * H i.1 b) (.inr hv)]
      rfl

omit [DecidableEq C] in
theorem factor_restrict (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) {d : ℕ} (hd : d ≠ 0) (ℓ : C → ℝ) :
    factor H hs d ℓ =
      factor (activeMatrix H) (fun i j => hs i.1 j.1) d (restrictVector H ℓ) := by
  unfold factor
  rw [partition_restrict H hn hs _ ℓ (.inl (by omega))]

end Clique

end ForestCliqueEquality
