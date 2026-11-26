import ForestCliqueEquality.ForestEquality
import ForestCliqueEquality.Spectral

open scoped BigOperators Matrix

namespace ForestCliqueEquality

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Colors that participate in at least one interaction. -/
abbrev Active (H : Matrix C C ℝ) := {i : C // ∃ j, 0 < H i j}

noncomputable instance (H : Matrix C C ℝ) : Fintype (Active H) := Fintype.ofFinite _

def activeMatrix (H : Matrix C C ℝ) : Matrix (Active H) (Active H) ℝ :=
  fun i j => H i.1 j.1

def restrictVector (H : Matrix C C ℝ) (x : C → ℝ) : Active H → ℝ := fun i => x i.1

noncomputable def extendVector (H : Matrix C C ℝ) (x : Active H → ℝ) : C → ℝ :=
  by
    classical
    exact fun i => if hi : ∃ j, 0 < H i j then x ⟨i,hi⟩ else 0

omit [DecidableEq C] in
@[simp] theorem restrict_extend (H : Matrix C C ℝ) (x : Active H → ℝ) :
    restrictVector H (extendVector H x) = x := by
  funext i
  exact dif_pos i.2

omit [Fintype C] [DecidableEq C] in
theorem zero_row_of_inactive (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    {i : C} (hi : ¬ ∃ j, 0 < H i j) (j : C) : H i j = 0 :=
  le_antisymm (le_of_not_gt fun h => hi ⟨j,h⟩) (hn i j)

theorem nonempty_active (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hS : H.IsHermitian) (hpos : OnePositiveEigenvalue hS) : Nonempty (Active H) := by
  by_contra! h
  have hzero : H = 0 := by
    ext i j
    exact zero_row_of_inactive H hn (fun hi => h.false ⟨i, hi⟩) j
  obtain ⟨i, hi, _⟩ := hpos
  have he := congrFun (hS.eigenvalues_eq_zero_iff.mpr hzero) i
  exact hi.ne' he

omit [Fintype C] [DecidableEq C] in
theorem active_rows (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i) :
    ∀ i : Active H, ∃ j : Active H, 0 < activeMatrix H i j := by
  intro i
  obtain ⟨j, hj⟩ := i.2
  exact ⟨⟨j, i.1, hs i.1 j ▸ hj⟩, hj⟩

omit [DecidableEq C] in
/-- Summing a function that vanishes outside the active colors. -/
theorem sum_active (H : Matrix C C ℝ) (f : C → ℝ)
    (hf : ∀ i, (¬ ∃ j, 0 < H i j) → f i = 0) :
    (∑ i, f i) = ∑ i : Active H, f i.1 := by
  classical
  let s : Finset C := Finset.univ.filter (fun i => ∃ j, 0 < H i j)
  have hmem (i : C) : i ∈ s ↔ ∃ j, 0 < H i j := by simp [s]
  calc
    _ = ∑ i ∈ s, f i :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hf i (fun h => hi ((hmem i).mpr h)))).symm
    _ = _ := by
      refine Finset.sum_bij (fun i hi => (⟨i, (hmem i).mp hi⟩ : Active H)) ?_ ?_ ?_ ?_
      · intro i hi
        simp
      · intro i hi j hj he
        exact congrArg Subtype.val he
      · intro i hi
        exact ⟨i.1, (hmem i.1).mpr i.2, rfl⟩
      · intros
        rfl

omit [DecidableEq C] in
theorem sum_active_le (H : Matrix C C ℝ) (f : C → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : Active H, f i.1) ≤ ∑ i, f i := by
  classical
  let g (i : C) := if ∃ j, 0 < H i j then f i else 0
  have hg := sum_active H g (fun i hi => by simp [g, hi])
  have h : (∑ i : Active H, g i.1) = ∑ i : Active H, f i.1 :=
    Finset.sum_congr rfl fun i _ => if_pos i.2
  rw [← h, ← hg]
  exact Finset.sum_le_sum (fun i _ => by unfold g; split; exact le_rfl; exact hf i)

omit [DecidableEq C] in
theorem active_row_sum (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) (i : C) (x : C → ℝ) :
    ∑ j, H i j * x j = ∑ j : Active H, H i j.1 * x j.1 := by
  refine sum_active H _ (fun j hj => ?_)
  rw [hs i j, zero_row_of_inactive H hn hj, zero_mul]

theorem bilinear_restrict (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) (x y : C → ℝ) :
    H.toBilin' x y = (activeMatrix H).toBilin' (restrictVector H x) (restrictVector H y) := by
  simp only [Matrix.toBilin'_apply, restrictVector, activeMatrix]
  rw [sum_active H (fun i => ∑ j, x i * H i j * y j)
    (fun i hi => by simp [zero_row_of_inactive H hn hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply sum_active H
  intro j hj
  simp [hs i.1 j, zero_row_of_inactive H hn hj]

theorem orthogonal_restrict (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) (horth : NonposOnOrthogonal H.toBilin') :
    NonposOnOrthogonal (activeMatrix H).toBilin' := by
  intro x y hx hy
  have hx' : 0 < H.toBilin' (extendVector H x) (extendVector H x) := by
    simpa only [bilinear_restrict H hn hs, restrict_extend] using hx
  have hy' : H.toBilin' (extendVector H x) (extendVector H y) = 0 := by
    simpa only [bilinear_restrict H hn hs, restrict_extend] using hy
  simpa only [bilinear_restrict H hn hs, restrict_extend] using horth _ _ hx' hy'

omit [DecidableEq C] in
theorem outer_restrict_iff (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) :
    HasOuterFactor (activeMatrix H) ↔ HasOuterFactor H := by
  classical
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨extendVector H a, fun i => ?_, fun i j => ?_⟩
    · unfold extendVector
      split
      · exact ha _
      · exact le_rfl
    · by_cases hi : ∃ k, 0 < H i k
      · by_cases hj : ∃ k, 0 < H j k
        · simpa [extendVector, hi, hj, activeMatrix] using he ⟨i,hi⟩ ⟨j,hj⟩
        · rw [hs i j, zero_row_of_inactive H hn hj, show extendVector H a j = 0 from dif_neg hj, mul_zero]
      · rw [zero_row_of_inactive H hn hi, show extendVector H a i = 0 from dif_neg hi, zero_mul]
  · rintro ⟨a, ha, he⟩
    exact ⟨restrictVector H a, fun i => ha i.1, fun i j => he i.1 j.1⟩

omit [DecidableEq C] in
theorem compatible_restrict_iff (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hs : ∀ i j, H i j = H j i) (x y : C → ℝ) :
    Compatible (activeMatrix H) (restrictVector H x) (restrictVector H y) ↔ Compatible H x y := by
  constructor
  · rintro ⟨c, hc, he⟩
    refine ⟨c, hc, funext fun i => ?_⟩
    by_cases hi : ∃ j, 0 < H i j
    · have h := congrFun he (⟨i,hi⟩ : Active H)
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        activeMatrix, restrictVector] at *
      simpa only [active_row_sum H hn hs i] using h
    · simp [Matrix.mulVec, dotProduct, zero_row_of_inactive H hn hi]
  · rintro ⟨c, hc, he⟩
    refine ⟨c, hc, funext fun i => ?_⟩
    have h := congrFun he i.1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      activeMatrix, restrictVector] at *
    simpa only [active_row_sum H hn hs i.1] using h

end ForestCliqueEquality
